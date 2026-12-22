# Fun 架构说明

本文档记录当前代码的分层结构、编译流水线、关键实现方式与工程组织。随着语言特性演进，这些结构与约定会按需调整。

## 1. 目录分区与依赖关系

当前仓库划分为四个顶层分区，依赖关系如下：

```mermaid
flowchart TD
  Tools["tools/\n命令行与诊断校验\n(FunTools / fun)"] --> Src["src/Fun/\n编译器内核\n(Fun)"]
  Proof["proof/Proof/\n操作语义与定理证明\n(Proof)"] --> Runtime["src/Fun/Runtime/\n运行时"]
  TestUnit["test/Unit/\nLean 单元测试\n(FunTest / test)"] --> Runtime
  TestLit["test/Lit/\nlit + FileCheck 测试"] --> Tools
  Src --> Runtime
```

- **`src/`（库 `Fun`）**：当前仅包含纯计算逻辑，不含文件 I/O、命令行入口或测试代码。
- **`src/Fun/Runtime/`**：当前仅包含 `IR.lean` 与 `Eval.lean`，不导入 `Common`、`Syntax`、`Elab` 等前端模块。
- **`proof/`（库 `Proof`）**：独立于 `src/` 存放形式语义与证明。其中 `Proof/Runtime/SmallStep.lean` 仅导入 `Fun.Runtime.IR`，不依赖 `Fun.Runtime.Eval`。
- **`tools/`（可执行程序 `fun`）**：负责文件读取、参数解析与 `--verify-diagnostics` 诊断校验，不导入 `Proof`。
- **`test/`**：`test/Unit/` 直接测试内部运行时表示；`test/Lit/` 将 `fun` 作为黑盒程序执行文件测试。

## 2. 编译与执行流水线

一段源码在 `src/Fun/Pipeline.lean` 中按以下顺序处理：

```mermaid
flowchart LR
  S["源码文本"] --> L["Lexer\n词法单元数组"]
  L --> P["Parser\n表层语法树 (SProgram)"]
  P --> E["Elab/Lower\n运行时中间表示 (RProgram)"]
  E --> V["Runtime/Eval\nValue 或 Trap"]
```

- **表层语法树**：`Surface.lean` 将值表达式与类型表达式统一表示为 `SExpr`，参数按 `ParamKind`（`comptime` / `value` / `using`）区分，函数记录 `isExposed`，`letIn` 记录 `isUsing`，调用实参以 `SCallArg` 记录 `isUsing`。词法器保留 `fun`、`let`、`true`、`false`、`comptime`、`using`、`expose` 七个关键字，其余名称按普通标识符解析。
- **调试输出格式**：`fun --dump-ast` 与 `fun --dump-ir` 分别输出 `SProgram` 与 `RProgram` 的紧凑 S-expression 文本（省略源码位置偏移），用于调试与 `FileCheck` 断言。

示例输出（`fun main(using trap: Trap) -> u64 { checked_div(6, 2) }`）：

```text
--dump-ast:
(program
  (fun main ((using-param trap (var Trap))) (var u64) (call checked_div (num 6) (num 2)))
)

--dump-ir:
(program (main 0)
  (func 0 (arity 0) (checked_div (num 6) (num 2)))
)
```

## 3. 当前关键实现机制

1. **变量索引、能力解析与擦除**
  - `Lower.lean` 校验参数段顺序（`comptime` -> 普通值参数 -> `using`），在单一词法作用域中跟踪普通 `u64` 变量与 `Trap` 能力绑定，并在降级至 `RExpr` 时完全擦除 `Trap` 形参、实参与局部绑定。
  - `Lower.lean` 将 `u64` 变量名转换为 de Bruijn 索引（`0` 表示最近的值绑定），跳过已擦除的 `Trap` 绑定，直接支持同名遮蔽并省略运行期按名查找。
  - 检查函数普通值形参时，`Lower.lean` 按声明顺序依次压入作用域栈，因此最后一个值参数位于索引 `0`。`Eval.lean` 调用函数时反转值实参列表 `argVals.reverse`，与静态索引保持一致。
  - 隐式 `using` 解析采用单步精确匹配：仅 `using` 形参与 `let using` 局部绑定进入隐式池，恰好 1 项匹配时自动填入，0 项或多项匹配时静态报错（可通过 `using <trap>` 显式覆盖）。
2. **停机证明方式**
  - 当前解析器与参考解释器都不使用 `partial def` 或步数计数器 `fuel`。
  - `Parser.lean` 按 `(tokens.size - pos) * 10 + rank` 递减证明递归下降停机。
  - `Lower.lean` 处理第 `fid` 个函数时，函数环境仅包含编号 `0 .. fid - 1` 的函数（`targetId < fid`）。`Eval.lean` 据此按字典序 `(bound, sizeOf expr)` 通过 Lean 停机检查。
3. **求值顺序与中止传播**
  - `IR.lean` 定义了三条二元算术原语：`wrappingAdd`、`checkedAdd`（溢出触发 `Trap.overflow`）与 `checkedDiv`（除零触发 `Trap.divideByZero`）。
  - `Eval.lean` 通过 `Except Trap` 按从左到右顺序求值，任意子表达式触发 `Trap.divideByZero` 或 `Trap.overflow` 时短路返回。
  - `Proof/Runtime/SmallStep.lean` 使用显式求值帧栈（CEK 状态机）独立描述该语义，并用单条 `trapBubble` 规则向上传播 `Trap`。

## 4. 模块封装、形式证明与代码风格

- **Lean 4 `module` 组织**：当前全部 `.lean` 文件均使用 `module` 语法。仅当公开签名引用到被导入类型时使用 `public import`（例如 `Pipeline.lean` 只公开导入 `Error` 与 `IR`，其余为私有导入）。
- **证明与公理范围**：`Runtime/Eval.lean` 将 `evalExpr`、`evalArgs`、`eval` 标记为 `@[expose] public def`，供 `Proof/Runtime/Eval.lean` 展开并证明 `Proof.Runtime.eval_correct`（覆盖 `Value` 与 `Trap` 冒泡）。当前证明不含 `sorry`、`admit` 与自定义 `axiom`。
- **代码风格**：`src/`、`tools/`、`test/` 与 `scripts/` 使用纯 ASCII，`proof/` 使用 Unicode 数学符号；全仓按 `.editorconfig` 控制 80 字符行宽与 2 空格缩进（Makefile 使用 Tab）；`lakefile.toml` 关闭 `autoImplicit` / `relaxedAutoImplicit` 并开启核心 linter。

## 5. 构建、检查与测试组织

顶层 `Makefile` 通过 `scripts/{lean,lit,style}/flow.mk` 组织全部流程：

- **`make check`**：执行 `lake build --wfail Fun Proof fun test`、全仓 `lake shake` 与 `editorconfig-checker`。
- **`make test`**：分别运行 `test/Unit/`（Lean 内部单元测试）与 `test/Lit/`（正向用 `FileCheck`，负例用 `fun --verify-diagnostics`）。
- **产物目录**：构建产物（`.lake/build/`）与 `lit` 临时目录（`.lake/lit/`）均存放在 `.lake/` 下。
