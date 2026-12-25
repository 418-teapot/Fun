# Fun 能力系统设计

本文档定义 Fun 语言能力（Capability）系统的目标语法、静态语义、类型内核隔离、运行时映射与演进边界。本文档描述目标设计，尚未在当前编译器中实现。

## 1. 设计目标与原则

Fun 能力系统围绕以下五项原则设计：

1. **权限即能力，授权即传参**：语言取消全局隐式环境权限（No Ambient Authority）与独立返回侧效应语法；外部资源访问、控制流中止与非终止边界均通过显式持有的能力对象表达。
2. **纯度硬隔离**：不含能力的函数与数据结构属于纯且确定终止的计算世界，可安全参与静态 `where` 契约与路径相等推理；任何能力类型与能力调用严禁进入 `where`、`comptime` 与 `Prop` 语境。
3. **显式传递与参数化模块**：所有纯接口字典与能力对象均作为普通参数显式传递，不引入隐式上下文查找或自动填充机制；多函数共享参数与重复转发通过参数化 `module` 显式绑定解决。
4. **可组合与最小权限**：能力对象复用结构体和函数语法。普通函数可以缩小权限、包装操作或替换测试依赖，无需专用处理器。
5. **权限令牌擦除**：纯权限令牌（如 `Trap`）在降级时擦除。外部资源保留实际的运行时句柄或结构体值。消除包装和间接调用属于编译优化目标。

## 2. 表层语法

### 2.1 `cap` 修饰符与能力声明

Fun 不引入独立的 `trait` 或 `interface` 关键字，能力对象与纯接口统一复用结构体与函数语法，通过 `cap` 修饰符标识能力边界：

```ebnf
StructDecl ::= [ "cap" ] "struct" IDENT [ "(" ParamList ")" ] "{" [ FieldList ] "}"
FnType     ::= [ "cap" ] "(" [ ParamList ] ")" "->" RetType
Closure    ::= [ "cap" ] "|" [ IdentList ] "|" Expr
```

结构规则：

- **能力结构体（`cap struct`）**：用于声明原子能力接口、权限衰减包装与组合能力包（如 `cap struct AppCaps`）。普通纯 `struct` 禁止包含任何 `cap` 类型字段或 `cap` 函数字段。
- **能力函数类型（`cap (...) -> ...`）**：表示捕获或调用了能力的非纯函数类型。`cap struct` 中的能力操作字段须声明为 `cap` 函数类型，确保单独提取该方法值后仍携带非纯标记，无法伪装为纯函数传入契约或纯高阶接口。
- **能力闭包（`cap |...| ...`）**：允许捕获外层作用域中的能力对象；普通纯闭包 `|...| ...` 严格禁止捕获任何能力对象。

### 2.2 三段参数顺序与参数化模块

函数参数、结构体头部参数与参数化模块头部参数统一按三段顺序组织：`comptime` -> 普通参数 -> `where`。各段内部及段间以逗号分隔，支持尾随逗号。

```ebnf
ParamList     ::= [ ComptimeList ] [ ValueList ] [ WhereList ]

ComptimeParam ::= "comptime" IDENT ":" TypeExpr
ValueParam    ::= IDENT ":" TypeExpr
WhereClause   ::= "where" [ IDENT ":" ] Expr

ModuleDecl    ::= "module" IDENT "(" [ ParamList ] ")" "{" { ModuleItem } "}"
ModuleInst    ::= "module" IDENT "=" IDENT "(" [ ArgList ] ")" [ ";" ]
LetStmt       ::= "let" IDENT [ ":" TypeExpr ] "=" Expr ";"
```

作用域与对齐规则：

- **`comptime` 段（第 1 段）**：声明泛型类型与编译期常量参数，作用域覆盖后续全部参数段与返回类型。所有 `comptime` 实参在调用点按位置显式传递，不做类型实参推断。
- **普通参数段（第 2 段）**：连续排列全部显式数据输入、纯接口字典与能力对象，调用点位置实参与形参一一对应。
- **`where` 段（第 3 段）**：声明静态前置契约。可以引用前两段中的纯参数，禁止引用能力对象或调用依赖能力的函数。
- **参数化模块绑定**：通过 `module M = Target(args...)` 一次性显式绑定一组 `comptime` 参数、纯字典或能力对象，后续通过 `M::f(...)` 调用模块内函数，避免在每个调用点重复转发共享参数。

### 2.3 核心能力模型

语言核心定义基础控制流和停机边界能力。标准库使用 `Result(T, E)` 表达可恢复错误，使用 `Option(T)` 表达值可能缺失。通用效应处理器主要面向并发与挂起，错误处理库也可以复用其机制。

- **`Trap`（不可恢复中止）**：用于标准库断言失败及其他不可恢复故障。普通错误处理器不能捕获 `Trap`。

```fun
cap struct Trap {
  abort: cap (reason: TrapReason) -> never,
}
```

- **`Div`（非终止计算）**：用于标识允许包含无停机证明的通用递归或常驻事件循环的计算。终止性检查还需考虑被调用能力内部的行为。
- **外部资源能力**：文件系统、网络、时钟、日志、硬件队列等均定义为具体粒度的 `cap struct`，并可通过普通函数衰减为更窄权限的子能力。

### 2.4 典型示例

```fun
// 1. 外部资源能力与权限衰减
cap struct FileSystem {
  read_abs:  cap (p: Path) -> Result(Bytes, IoErr),
  write_abs: cap (p: Path, data: Bytes) -> Result(unit, IoErr),
}

cap struct ReadOnlyDir(root: Path) {
  read: cap (rel: RelPath) -> Result(Bytes, IoErr),
}

fun restrict_read_only(
  root: Path,
  fs: FileSystem,
) -> ReadOnlyDir(root) {
  ReadOnlyDir {
    read: cap |rel| {
      let full = join_path(root, rel);
      fs.read_abs(full)
    },
  }
}

// 2. 装饰器包装（为能力叠加日志审计）
fun with_logging(
  root: Path,
  inner: ReadOnlyDir(root),
  log: Logger,
) -> ReadOnlyDir(root) {
  ReadOnlyDir {
    read: cap |rel| {
      log.info("read file");
      inner.read(rel)
    },
  }
}

// 3. 参数化模块绑定同一排序字典，供契约检查与二分查找共用
module Search(comptime T: Type, ord: Ord(T)) {
  #[unfold]
  fun is_sorted(xs: Array(T)) -> bool {
    ...
  }

  fun binary_search(
    xs: Array(T),
    target: T,
    where is_sorted(xs),
  ) -> Option(u64) {
    ...
  }
}

fun binary_search_checked(
  comptime T: Type,
  xs: Array(T),
  target: T,
  ord: Ord(T),
  trap: Trap,
) -> Option(u64) {
  module S = Search(T, ord);
  trap.assert(S::is_sorted(xs));
  S::binary_search(xs, target)
}

// 4. 入口注入、权限衰减与局部模块显式绑定能力
module ConfigLoader(
  root: Path,
  dir: ReadOnlyDir(root),
  trap: Trap,
) {
  fun load(name: RelPath) -> Config {
    match dir.read(name) {
      Ok(bytes) => parse_config(bytes),
      Err(_)    => trap.abort(IoFailure),
    }
  }
}

fun main(
  trap: Trap,
  fs: FileSystem,
  log: Logger,
) -> u64 {
  let root = Path::from("/etc/app");
  let raw_dir = restrict_read_only(root, fs);
  let dir = with_logging(root, raw_dir, log);

  module audited = ConfigLoader(root, dir, trap);
  module plain = ConfigLoader(root, raw_dir, trap);

  let cfg1 = audited::load(RelPath::from("app.conf"));
  let cfg2 = plain::load(RelPath::from("alt.conf"));
  cfg1.port + cfg2.port
}
```

## 3. 静态语义与 Elaborator 规则

### 3.1 `cap` 传播与纯度铁律

编译器通过以下四条静态规则维护纯计算世界与受控能力世界的隔离：

1. **结构体纯度闭合**：普通 `struct` 禁止包含任何 `cap` 类型字段或 `cap` 函数字段；包含能力的复合结构必须声明为 `cap struct`。
2. **禁止进入证明世界**：`cap` 类型、能力实例以及任何依赖 `cap` 参数的函数调用，一律禁止出现在 `where`、`comptime` 与 `Prop` 语境中。
3. **禁止纯闭包捕获能力**：普通纯函数类型 `(A) -> B` 及其闭包 `|...| ...` 禁止捕获外层作用域中的任何 `cap` 值；捕获能力的闭包必须显式标为 `cap |...| ...`，其类型为 `cap (A) -> B`。
4. **禁止全局能力常量**：任何 `cap` 类型禁止声明为顶层常量或全局静态变量。源头能力仅允许由程序/隔离域入口注入，或由极少数受隔离的底层特权原语模块创建。

### 3.2 显式参数传递与参数化模块规则

Elaborator 不维护隐式上下文池，也不执行隐式参数填充或类型实参推断：

- **显式调用**：纯接口字典（如 `Ord(T)`）与能力对象（如 `Trap`、`FileSystem`）均按普通参数在调用点显式传递。纯字典可作为顶层纯常量导入并参与 `where` 契约；`cap struct` 禁止全局声明且禁止进入 `where`。
- **定义点独立检查**：参数化 `module` 在定义处由 Elaborator 提升为带前缀参数的顶层函数，并以抽象参数完成一次完整的类型检查与契约验证，不将检查延迟到实例化点。
- **实例绑定与展开**：顶层 `module M = Target(args...)` 仅允许绑定编译期值与顶层纯常量（禁止绑定 `cap` 对象）；函数体内的局部 `module m = Target(args...)` 可绑定局部运行时值与 `cap` 能力对象（若实参为复合表达式，则先求值并绑定至临时局部量，避免每次调用重复求值）。调用 `m::f(x)` 时，Elaborator 直接将其展开为带实例化前缀的显式函数调用；相同实参的实例化展开后在内核中定义相等。

### 3.3 `Trap` 断言与中止边界

普通标准库不持有也不触发 `Trap`，一切运行时中止操作统一收口到 `Trap` 能力自身（`trap.abort` 与 `trap.assert`）。`trap.assert(cond)` 在调用点接收一个可执行的 `bool`：条件为假时调用 `trap.abort(ContractViolation)`；条件为真时正常返回，后续路径可使用 `cond == true`。

返回契约 `(unit, where cond)` 只引用纯参数 `cond`。能力调用不能进入编译期证明。擦除 `trap` 令牌与证明分量时，仍须保留运行时检查的行为。接口定义和示例见 [`Trap` 断言与静态契约](contracts.md#6-trap-断言与静态契约)。

### 3.4 能力与重数的正交组合

`cap` 标识纯度与权限边界，重数（`0` / `1` / `ω`）标识擦除与所有权边界，二者正交组合：

- **`0`-multiplicity**：编译期类型、常量与 `where` 证明（运行时完全擦除，禁止含 `cap`）。
- **`ω`-multiplicity + `cap`**：可共享或只读能力（如 `Trap`、`Div`、`ReadOnlyDir`、`Logger`），可在同一作用域内多次使用与传递。
- **`1`-multiplicity + `cap`**：独占写权或硬件交接能力（如独占张量缓冲区、DMA 通道、跨隔离域交换内存块），通过线性所有权防止数据竞争并支撑标量与张量单元之间的零拷贝安全交接。

## 4. 类型内核与运行时映射

类型内核采用**二元纯度格索引宇宙 `U(Purity)`**维护纯计算与能力边界的硬隔离，同时支持通用容器跨纯度复用：

- **纯度格与索引宇宙 `U(p)`**：内核定义二元纯度格 `Purity ::= Pure | Impure`（合并运算 `⊔` 满足 `Pure ⊔ Pure = Pure`，其余为 `Impure`），并以 `p : Purity` 索引宇宙 `U(p)`。表层 `Type` 对应 `U(Pure)`，表层 `Cap` 对应 `U(Impure)`。
- **跨纯度泛型与正向查表**：通用容器与多态函数可在表层声明 `comptime T: AnyType`，由前端展开为内核参数 `(0 p: Purity, 0 T: U(p))`。调用点（如 `Option(u64)`、`Result(File, IoErr)`）由前端对显式给出的类型实参执行正向类型查表确定纯度 `p`，无需统一化搜索；复合容器纯度取元素纯度的并（如 `Option(u64) : U(Pure)`，`Result(File, IoErr) : U(Impure)`）。
- **纯函数与能力函数分离（`Π` vs `Π_cap`）**：纯函数 `Π` 仅接受纯宇宙参数并产生纯宇宙结果，可参与 `conv` 归约与静态契约；凡参数含 `U(Impure)` 或显式标为 `cap` 的函数均映射为 `Π_cap`（位于 `U(Impure)`），其能力原语在 `conv` 中永不展开求值。
- **防逻辑爆炸规则**：在 `0`-multiplicity 证明上下文（`where`、`comptime`、`Prop`）中仅接受 `U(Pure)` 宇宙的项，彻底屏蔽一切 `U(Impure)` 项、抽象 `AnyType` 值与 `Π_cap` 调用。`trap.abort(reason) : never` 仅允许在运行期可执行死分支中消去结果类型，绝不能作为 `0`-multiplicity 证明项构造 `Empty`。

Elaborator 完成纯度检查、闭包捕获检查与参数化模块展开后，表层能力结构按以下规则降级至类型内核、运行时 IR 与操作语义层：

| 表层构造 | 类型内核与 Elaborator 表示 | 运行时 IR 表示 | 操作语义与形式证明 |
| :--- | :--- | :--- | :--- |
| 无 `cap` 纯函数 | 纯总 Cubical HoTT 函数 `Π`（位于 `U(Pure)`） | 普通 `RFunc` | 纯确定终止归约；满足 `Trap-Freedom` |
| 纯接口字典（如 `Ord(T)`） | 普通纯结构体参数（位于 `U(Pure)`） | 普通结构体值参数 | 与普通纯函数一致 |
| `trap: Trap` | 位于 `U(Impure)` 的能力令牌，触发函数归为 `Π_cap` | 零大小令牌，形参与实参完全擦除 | 映射至 `Except Trap Value` 与 CEK `trapBubble` |
| `trap.abort(reason)` | 仅在 `Π_cap` 可执行分支合法的底类型原语，禁止进 `0`-重数证明 | 原语中止指令（`.trap reason`） | 步进至 `State.trap` 并沿帧栈冒泡 |
| 外部资源/装饰器 `cap struct` | 位于 `U(Impure)` 的受控非纯结构体，能力原语在 `conv` 中不可归约 | 普通结构体/句柄值与闭包记录 | 带可观测外部事件的小步语义（LTS） |
| 含能力元素的通用容器（如 `Result(File, IoErr)`） | `U(Impure)` 宇宙中的实例化容器，禁止进入 `where`/`comptime` | 普通容器值与句柄字段 | 沿容器结构保持能力隔离与外部事件语义 |

上述映射覆盖普通能力调用。若允许能力闭包封装其他能力，仅检查签名中是否直接声明 `Trap` 无法证明无中止。间接效应与可挂起调用的验证边界见[语言设计与风险分析](../language-design.md#14-根本性风险与验证条件)。

## 5. 故障边界与系统层衔接

能力模型将语言层安全规则与更低层系统架构保持一致：

- **隔离域故障边界**：`Trap` 对应轻量隔离域级的不可恢复中止（Fail-Fast），不在语言内引入跨栈异常展开或局部捕获机制。隔离域因 `Trap` 退出后，由外层极小内核整块回收其堆内存、算力与能力槽，并由监督树依据显式持久化检查点执行重启恢复。
- **全栈能力同构**：语言层 `cap struct` 向下可映射至硬件最小能力原语（标量内存边界、外设 DMA 与张量块访存权限），中间与内核能力槽及吊销机制衔接，向上可自然延伸为分布式场景下的密码学能力引用。

## 6. 待决与后续演进事项

以下问题将在后续阶段结合类型内核、运行时与系统原型逐步定案：

1. **非逃逸局部高阶闭包**：为 `Array::map` 等高阶函数确定非逃逸局部回调语法（如 `local cap (A) -> B`）及作用域防逃逸检查规则，使同一高阶函数同时兼容纯回调与捕获能力的回调。
2. **线性能力的表层语法与借用规则**：确定 `1`-multiplicity 线性能力的修饰语法（如 `linear` / `own`）、受控借用形式，以及与底层资源消费原语的统一规则。
3. **能力吊销标准抽象**：明确跨隔离域与多租户场景下的低成本能力吊销模式（间接代理或世代号校验）在标准库中的统一封装形式。
4. **样板代码派生机制**：评估是否引入编译期委托与拆包派生机制，以消除能力装饰器方法转发与能力组合包拆解的重复代码。
5. **One-shot 定界续体与可挂起能力（第二代效应系统演进）**：明确并发与协作控制流（如 `Async`、`Yield`、用户态调度）是保持纯状态机与显式消息驱动，还是在现有 `cap struct` 与 `local` 非逃逸闭包之上沿第二代效应系统（词法能力传递式定界处理器）演进。若引入定界续体，须守住以下边界：
  - 以局部词法处理器（`handle`）构造可挂起能力对象，不另起返回侧效应行多态；
  - 仅支持与线性所有权兼容的 One-shot（`1`-multiplicity）定界续体，排除破坏线性资源的 Multi-shot 续体，并明确续体未恢复丢弃时的线性资源安全规则；
  - 区分长期能力与局部短命能力的存活区域，防止局部定界能力逃逸出所属处理器作用域；
  - 操作语义层沿 CEK 显式帧栈扩展定界提示帧（`prompt`），尽可能消除普通能力调用的续体开销。
