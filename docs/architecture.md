# Fun 架构说明

本文档记录当前代码的分层结构、编译流水线、关键实现方式与工程组织。随着语言特性演进，这些结构与约定会按需调整。

## 1. 目录分区与依赖关系

当前仓库划分为四个顶层分区，依赖关系如下：

```mermaid
flowchart TD
  Tools["tools/\n命令行与诊断校验\n(FunTools / fun)"] --> Pipeline["src/Fun/Pipeline.lean\n编译与执行流水线"]
  Pipeline --> Syntax["src/Fun/Syntax/\n词法、解析与表层 AST"]
  Pipeline --> Elab["src/Fun/Elab/\n前端精化 (Syntax -> Core)"]
  Pipeline --> Core["src/Fun/Core/\n纯可信类型内核 (TCB)"]
  Pipeline --> Lower["src/Fun/Lower/\n擦除降级 (Core -> Runtime)"]
  Pipeline --> Runtime["src/Fun/Runtime/\n独立运行时 IR 与解释器"]
  Elab --> Syntax
  Elab --> Core
  Lower --> Core
  Lower --> Runtime
  Proof["proof/Proof/\n形式语义与定理证明\n(Proof)"] --> Core
  Proof --> Lower
  Proof --> Runtime
  TestUnit["test/Unit/\nLean 单元测试\n(FunTest / test)"] --> Core
  TestUnit --> Lower
  TestUnit --> Runtime
  TestLit["test/Lit/\nlit + FileCheck 测试"] --> Tools
```

- **`src/`（库 `Fun`）**：当前仅包含纯计算逻辑，不含文件 I/O、命令行入口或测试代码，内部按严格无环分层组织：
  - **`Common/`**：源码位置 `Loc.lean`、分阶段错误 `Error.lean`（区分 `lex` / `parse` / `elab` / `core` / `lower`）与共享定宽整数表示 `Int.lean`（`u8`/`u16`/`u32`/`u64` 与 `s8`/`s16`/`s32`/`s64`）。
  - **`Syntax/`**：表层语法树 `Surface.lean`、词法分析器 `Lexer.lean` 与递归下降解析器 `Parser.lean`。
  - **`Core/`**：可信类型内核（`Syntax.lean`、`NbE.lean`、`Lia.lean`、`Check.lean`），零后端依赖，不导入 `Lower` 或 `Runtime`。
  - **`Runtime/`**：独立运行时语义（`IR.lean`、`Eval.lean`），仅依赖 `Common/Int.lean`，不导入 `Syntax`、`Elab`、`Core` 或 `Lower`。
  - **`Elab/`**：`Syntax -> Core` 精化层，拆分为预置类型与内置算符 `Builtin.lean`、词法环境与 NbE 封装 `Context.lean`、诊断格式化 `Format.lean`、线性整数算术证明合成 `Lia.lean`、整数等式同余证明合成 `EqCongr.lean` 与双向精化器 `Elaborator.lean`。
  - **`Lower/`**：`Core -> Runtime` 降级层（`Erase.lean`），连接 `Core` 与 `Runtime`。
- **`proof/`（库 `Proof`）**：独立于 `src/` 存放形式语义与证明，包含 `Proof/Core/`（Core TT 语法、NbE 与类型健全性）、`Proof/Lower/`（擦除语义等价与纯程序无 `Trap`）与 `Proof/Runtime/`（小步语义与求值正确性）。其中 `Proof/Runtime/SmallStep.lean` 仅导入 `Fun.Runtime.IR`，不依赖 `Fun.Runtime.Eval`。
- **`tools/`（可执行程序 `fun`）**：负责文件读取、参数解析与 `--verify-diagnostics` 诊断校验，不导入 `Proof`。
- **`test/`**：`test/Unit/` 直接测试内部 `Core`、`Lower` 与 `Runtime` 表示；`test/Lit/` 将 `fun` 作为黑盒程序执行文件测试。

## 2. 编译与执行流水线

一段源码在 `src/Fun/Pipeline.lean` 中按以下顺序处理：

```mermaid
flowchart LR
  S["源码文本"] --> L["Lexer\n词法单元数组"]
  L --> P["Parser\n表层语法树 (SProgram)"]
  P --> E["Elab\nCore TT (CProgram)"]
  E --> K["Core/Check\n内核类型校验"]
  K --> C["Lower/Erase\n运行时中间表示 (RProgram)"]
  C --> V["Runtime/Eval\nValue 或 Trap"]
```

- **表层语法树**：`Surface.lean` 定义顶层声明 `SDecl`（类型别名 `STypeAlias` 与函数 `SFunc`）、解构模式 `SPat`（变量与嵌套元组），并相互递归定义 `SType`（含普通类型表达式、多约束精化 `refine` 与带交错 `where` 的元组 `tuple`）与 `SExpr`（支持 `unitLit`、`tupleLit`、`typeLit`、`letIn`（含模式与可选类型标注）、`seq`、条件表达式 `ifExpr`、逻辑非 `not`、比较/逻辑/算术二元运算、方法调用 `methodCall` 与位置投影 `proj`），参数 `SParam` 区分类型形参（`comptime` / 普通值）与契约形参 `contract`（`where`），函数以 `attrs : List SAttr` 记录声明属性（当前支持 `#[unfold]` 与 `#[decreases(expr)]`）。词法器保留 `fun`、`type`、`let`、`true`、`false`、`if`、`else`、`comptime`、`where` 九个关键字，其余名称按普通标识符解析。
- **调试输出格式**：`fun --dump-ast` 与 `fun --dump-ir` 分别输出 `SProgram` 与 `RProgram` 的紧凑 S-expression 文本（省略源码位置偏移），用于调试与 `FileCheck` 断言。

示例输出（`fun main() -> u64 { 6 / 2 }`）：

```text
--dump-ast:
(program
  (fun main () (var u64) (bin / (num 6) (num 2)))
)

--dump-ir:
(program (main 0)
  (func 0 (arity 0) (div_unchecked (int u64 6) (int u64 2)))
)
```

## 3. 当前关键实现机制

1. **双向类型检查、依赖求值与擦除**
  - `Elab/Builtin.lean` 集中定义预置类型（`Type`、`u8`/`u16`/`u32`/`u64`、`s8`/`s16`/`s32`/`s64`、`bool`、`unit`、`never`、`Trap`）与内置算符（`wrapping_add`、`wrapping_sub`、`wrapping_mul`）；`Elab/Context.lean` 维护增量构建的 `CProgram`、函数元数据 `FuncMeta`、词法作用域 `LocalBinding` 与 NbE 薄封装；`Elab/Format.lean` 负责面向诊断的语义值格式化。
  - `Elab/Elaborator.lean` 执行双向类型检查（`infer` / `check`），支持 `type` 透明类型别名（降级为返回 `Space 0` 的纯编译期 `#[unfold]` 定义）、匿名元组与嵌套解构绑定 `let (a, b) = expr;`（含可选类型标注与前端单字段子句筛选）、多条及交错 `where` 约束（函数参数与元组类型统一支持 `where` 交错）、无默认回退的整数字面量范围检查、负整数字面量、比较/算术双边类型传播、语句 `;` 拆包、`trap.abort()`/`trap.assert(cond)`、中缀 `a + b`/`a - b`/`a * b`（前端校验防溢出契约并降级为带 `0`-重数证明绑定的回绕原语）、中缀 `a / b`/`a % b`（无符号除零与有符号 `MIN / -1` 溢出双契约）与自动证明搜寻 `findProof`（基于 `propWeaken` / `propAndIntro`、合取/析取/`boolRec` 结构分解、析取引入/交换、`Elab/Lia.lean` 合成的 `LiaCert` 线性整数算术证明，以及 `Elab/EqCongr.lean` 合成的 `intEqSubst` 整数等式替换与同余证明），同时校验显式能力传递与隔离（`Trap`）、`comptime` 运行期逃逸限制、声明属性（`#[unfold]` 与 `#[decreases(expr)]`）以及可终止纯自递归调用 `Term.recCall` 的度量递减证明，并通过 `Core/NbE.lean`（带 `tyEnv` 的类型导向转换、`Space 0` 的 `baseOf`/`predOf` 正交判等、`Prop` 子句集合双向包含判等与布尔比较否定归约）执行规范化与转换判定。
  - `Core/Check.lean` 作为独立的极小内核类型检查器运行在 `Elab` 与 `Lower/Erase` 之间，独立复核 `CProgram` 的类型（含 `Prop` 宇宙与 `propTrue`/`isTrue`/`propAnd`/`predOf`/`propAndIntro`/`propWeaken`/`liaProof`/`intEqSubst`/`trueIntro`/`falseElim`、基于 `Core/Lia.lean` 的无搜索 `LiaCert` 校验、路径依赖 `boolRec` 与擦除态 `Prop` motive、参数化定宽整数 `intTy`/`intLit`、纯回绕算术与无检查除余 `divUnchecked`、`bool`、`unit`、`never`、`ann`、纯/能力 `Pi`、正交原生 $n$-元组 `tupleTy`/`tupleLit`/`tupleProj` 与精化 `refineTy`/`baseOf`/`refineMk`/`unrefine`/`proofOf`、非累积宇宙提升 `Lift`、携带无符号整数度量 `CDef.decreases` 的纯自递归定义与 `Term.recCall` 递减证明，以及返回 `Space 0` 的纯编译期类型定义）、重数逃逸、能力隔离（禁止在纯函数与 `0`-重数上下文中使用 `trapAbort`，禁止能力进入元组、精化与 `Lift`）与入口签名（拒绝运行期参数与 `0`-重数参数，要求返回底层为定宽整数的类型）；`Proof/Core/Typing.lean` 证明了其相对于声明式类型规则的健全性、纯度隔离、燃料单调性与不含 `divUnchecked` 的纯程序无 `Trap` 性质；`Proof/Core/Soundness.lean`（依托 `Proof/Core/Soundness/` 中的逻辑关系、强归纳燃料求值与分层语义宇宙子模块）进一步证明了宇宙层级不超过 `Space 2` 的纯 Core 程序（含 `divUnchecked` 除法与余数及带 `CDef.decreases` 的纯自递归函数）的端到端停机性与无 `Trap` 性质。
  - `Lower/Erase.lean` 将饱和调用的 `CProgram` 擦除降级为无类型 `RProgram`：剥离全部 `Mult.zero`（`comptime`、`Prop` 证明、`boolRec` 路径前提、`divUnchecked` 非零与防溢出证明、`recCall` 递减证明、`refineMk`/`unrefine` 包装与 `proofOf`）、声明级终止度量 `CDef.decreases`、类型标注 `ann`、宇宙提升 `lift`/`lower` 与零大小能力（`Trap`）参数和局部绑定，将 `tupleLit`/`tupleProj` 降级为右嵌套 `RExpr.pair`/`fst`/`snd`，将 `recCall` 降级为普通 `RExpr.call`，将纯编译期类型定义降级为不可达空占位以保持定义下标一一对应，并将剩余变量重映射为紧凑的 de Bruijn 索引；`Proof/Lower/Erase.lean` 按任意运行时类型 `RTy` 证明了擦除良构性与语义等价。
2. **停机证明方式**
  - 当前解析器、精化器、内核类型检查器、擦除器与参考解释器都不使用 `partial def`。
  - `Parser.lean` 按 `(tokens.size - pos, rank)` 字典序递减证明递归下降停机。
  - `Elab/Elaborator.lean` 按 `(sizeOf expr, ...)` / `(sizeOf args, ...)` 的良基字典序证明结构停机，并将 `Core.defaultFuel` 传入 `Core.NbE` 执行编译期求值与转换检查。
  - `Core/Check.lean` 按 `(termSize t, ...)` 证明双向内核检查停机；`Elab/Elaborator.lean` 处理第 `fid` 个函数时，仅允许调用编号 `0 .. fid - 1` 的前置函数（`targetId < fid`）或携带 `#[decreases(expr)]` 的自身（`Term.recCall`）；`Lower/Erase.lean` 按 `2 * termSize t` 通过 Lean 停机检查；`Runtime/Eval.lean` 采用燃料索引（`evalFuel`）显式传递燃料并在 `Runtime.defaultEvalFuel` 上执行求值。
3. **求值顺序与中止传播**
  - `IR.lean` 定义了 `Value`（`int`、`bool`、`unit`、`pair`）、`Trap`（`divideByZero`、`overflow`、`contractViolation`）、二元组构造与投影（`.pair`/`.fst`/`.snd`）、短路条件分支 `.ifElse`、顺序求值 `.seq`、直接中止 `.trap`，以及二元原语：`wrappingAdd`/`wrappingSub`/`wrappingMul`、`eq`/`ne`/`lt`/`le` 与 `divUnchecked`/`remUnchecked`（除零触发 `Trap.divideByZero`，有符号 `MIN / -1` 与 `MIN % -1` 触发 `Trap.overflow`）。
  - `Eval.lean` 通过燃料索引函数 `evalFuel`（返回 `Option (Except Trap Value)`）按从左到右顺序求值，任意子表达式触发 `Trap` 时短路返回；顶层 `eval` 在默认燃料 `Runtime.defaultEvalFuel`（`1000000` 层调用深度）上求值，燃料耗尽时返回 `Trap.contractViolation`。
  - `Proof/Runtime/SmallStep.lean` 使用显式求值帧栈（CEK 状态机）独立描述该语义，并用单条 `trapBubble` 规则向上传播 `Trap`。

## 4. 模块封装、形式证明与代码风格

- **Lean 4 `module` 组织**：当前全部 `.lean` 文件均使用 `module` 语法。仅当公开签名引用到被导入类型时使用 `public import`（例如 `Pipeline.lean` 只公开导入 `Error` 与 `IR`，其余为私有导入）。
- **证明与公理范围**：`Core/{Syntax,NbE,Check}.lean`、`Lower/Erase.lean` 与 `Runtime/Eval.lean` 将供形式化证明展开的定义标记为 `@[expose] public def`，由 `Proof/Core/`、`Proof/Lower/` 与 `Proof/Runtime/` 分别证明 Core 静态类型健全性、纯度隔离、擦除语义等价与运行时求值正确性。全部证明不含 `sorry`、`admit` 与自定义 `axiom`。
- **代码风格**：`src/`、`tools/`、`test/` 与 `scripts/` 使用纯 ASCII，`proof/` 使用 Unicode 数学符号；全仓按 `.editorconfig` 控制 80 字符行宽与 2 空格缩进（Makefile 使用 Tab）；`lakefile.toml` 关闭 `autoImplicit` / `relaxedAutoImplicit` 并开启核心 linter。

## 5. 构建、检查与测试组织

顶层 `Makefile` 通过 `scripts/{lean,lit,style}/flow.mk` 组织全部流程：

- **`make check`**：执行 `lake build --wfail Fun Proof fun test`、全仓 `lake shake` 与 `editorconfig-checker`。
- **`make test`**：分别运行 `test/Unit/`（Lean 内部单元测试）与 `test/Lit/`（正向用 `FileCheck`，负例用 `fun --verify-diagnostics`）。
- **产物目录**：构建产物（`.lake/build/`）与 `lit` 临时目录（`.lake/lit/`）均存放在 `.lake/` 下。
