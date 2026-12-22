# Fun 能力系统设计

本文档定义 Fun 语言能力（Capability）系统的目标语法、静态语义、类型内核隔离、运行时映射与演进边界。本文档描述目标设计，尚未在当前编译器中实现。

## 1. 设计目标与原则

Fun 能力系统围绕以下五项原则设计：

1. **权限即能力，授权即传参**：语言取消全局隐式环境权限（No Ambient Authority）与独立返回侧效应语法；外部资源访问、控制流中止与非终止边界均通过显式持有的能力对象表达。
2. **纯度硬隔离**：不含能力的函数与数据结构属于纯且确定终止的计算世界，可安全参与静态 `where` 契约与路径相等推理；任何能力类型与能力调用严禁进入 `where`、`comptime` 与 `Prop` 语境。
3. **统一上下文传递**：`using` 仅定义基于当前作用域唯一匹配的上下文参数自动填充规则，统一服务纯接口字典（如 `Ord(T)`）与能力对象（如 `Trap`、`FileSystem`）；纯度与安全红线由 `struct` 与 `cap struct` 的类型定义区分。
4. **可组合与最小权限衰减**：能力对象复用结构体与函数字段语法，支持通过普通函数实现权限衰减、装饰器包装与测试替换，不引入独立效应处理器或宏改写机制。
5. **零额外运行时开销与全栈同构**：纯权限令牌（如 `Trap`）在降级至运行时中间表示时完全擦除；外部资源能力降级为普通运行时句柄或结构体值，并与底层硬件能力、隔离域内核及跨节点密码学能力保持同构。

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

### 2.2 四段参数顺序与 `using` 语法

函数参数与结构体头部参数统一按四段顺序组织：`comptime` -> 普通参数 -> `using` -> `where`。各段内部及段间以逗号分隔，支持尾随逗号。

```ebnf
ParamList     ::= [ ComptimeList ] [ ValueList ] [ UsingList ] [ WhereList ]

ComptimeParam ::= "comptime" IDENT ":" TypeExpr
ValueParam    ::= IDENT ":" TypeExpr
UsingParam    ::= "using" IDENT ":" TypeExpr
WhereClause   ::= [ "check" ] "where" [ IDENT ":" ] Expr

LetStmt       ::= "let" [ "using" ] IDENT [ ":" TypeExpr ] "=" Expr ";"
CallArg       ::= [ "using" ] Expr
```

作用域与对齐规则：

- **`comptime` 段（第 1 段）**：声明泛型类型与编译期常量参数，作用域覆盖后续全部参数段与返回类型。
- **普通参数段（第 2 段）**：连续排列全部显式数据输入，使调用点位置实参与形参保持一对一连续对齐。
- **`using` 段（第 3 段）**：声明由当前作用域自动填充的上下文参数，可引用前两段的 `comptime` 参数与普通值参数（例如 `root: Path, using dir: ReadOnlyDir(root)`）。
- **`where` 段（第 4 段）**：声明静态前置契约与显式运行时检查 `check where`，作用域覆盖前三段参数，并校验 `check where` 所需的 `Trap` 能力。
- **隐式上下文绑定与覆盖**：`let using x = expr;` 将值加入当前词法作用域的隐式上下文池；普通 `let x = expr;` 不进入隐式池。调用点可通过 `using expr` 显式覆盖自动填充。

### 2.3 核心能力模型

语言核心仅定义极少数基础控制流与停机边界能力，业务级可恢复错误一律通过普通代数数据类型 `Result(T, E)` 表达：

- **`Trap`（不可恢复中止）**：用于表达运行时契约检查失败（`check where`）与不可恢复故障中止。

```fun
cap struct Trap {
  abort: cap (reason: TrapReason) -> Never,
}
```

- **`Div`（非终止计算）**：用于标识允许包含无停机证明的通用递归或常驻事件循环的计算；不持有 `Div` 能力的函数必须满足总停机要求。
- **外部资源能力**：文件系统、网络、时钟、日志、硬件队列等均定义为具体粒度的 `cap struct`，并可通过普通函数衰减为更窄权限的子能力。

### 2.4 典型示例

```fun
// 1. 外部资源能力与权限衰减
cap struct FileSystem {
  read_abs:  cap (p: Path) -> Result(Bytes, IoErr),
  write_abs: cap (p: Path, data: Bytes) -> Result(Unit, IoErr),
}

cap struct ReadOnlyDir(root: Path) {
  read: cap (rel: RelPath) -> Result(Bytes, IoErr),
}

fun restrict_read_only(
  root: Path,
  using fs: FileSystem,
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
  using log: Logger,
) -> ReadOnlyDir(root) {
  ReadOnlyDir {
    read: cap |rel| {
      log.info("read file");
      inner.read(rel)
    },
  }
}

// 3. 纯类型类 Ord(T) 与能力对象 Trap 共用 using，纯度由类型定义区分
fun binary_search(
  comptime T: Type,
  xs: Array(T),
  target: T,
  using ord: Ord(T),
  where is_sorted(xs),
) -> Option(u64) {
  ...
}

fun binary_search_checked(
  comptime T: Type,
  xs: Array(T),
  target: T,
  using ord: Ord(T),
  using trap: Trap,
  check where is_sorted(xs),
) -> Option(u64) {
  binary_search(xs, target)
}

// 4. 入口注入、let using 绑定与显式覆盖
fun load_config(
  root: Path,
  name: RelPath,
  using dir: ReadOnlyDir(root),
  using trap: Trap,
) -> Config {
  match dir.read(name) {
    Ok(bytes) => parse_config(bytes),
    Err(_)    => trap.abort(IoFailure),
  }
}

fun main(
  using trap: Trap,
  using fs: FileSystem,
  using log: Logger,
) -> u64 {
  let root = Path::from("/etc/app");
  let raw_dir = restrict_read_only(root);
  let using dir = with_logging(root, raw_dir);

  let cfg1 = load_config(root, RelPath::from("app.conf"));
  let cfg2 = load_config(root, RelPath::from("alt.conf"), using raw_dir);
  cfg1.port + cfg2.port
}
```

## 3. 静态语义与 Elaborator 规则

### 3.1 `cap` 传播与纯度铁律

编译器通过以下四条静态规则维护纯计算世界与受控能力世界的隔离：

1. **结构体纯度闭合**：普通 `struct` 禁止包含任何 `cap` 类型字段或 `cap` 函数字段；包含能力的复合结构必须声明为 `cap struct`。
2. **禁止进入证明世界**：`cap` 类型、能力实例以及任何依赖 `cap` 参数（无论显式还是 `using`）的函数调用，一律禁止出现在 `where`、`comptime` 与 `Prop` 语境中。
3. **禁止纯闭包捕获能力**：普通纯函数类型 `(A) -> B` 及其闭包 `|...| ...` 禁止捕获外层作用域中的任何 `cap` 值；捕获能力的闭包必须显式标为 `cap |...| ...`，其类型为 `cap (A) -> B`。
4. **禁止全局能力常量**：任何 `cap` 类型禁止声明为顶层常量或全局静态变量。源头能力仅允许由程序/隔离域入口注入，或由极少数受隔离的底层特权原语模块创建。

### 3.2 `using` 隐式解析规则

Elaborator 在类型检查阶段将全部 `using` 参数消解为显式参数：

- **隐式上下文池**：仅当前词法作用域中的 `using` 形参、`let using` 局部绑定以及导入作用域的纯接口字典实例参与隐式解析；普通 `let` 绑定不进入隐式池。
- **单步唯一匹配原则**：当被调函数需要 `using x: T` 且调用点未显式提供时，Elaborator 仅在当前隐式池中按类型做**单步精确匹配**（不执行递归实例合成或回溯搜索，以避免搜索停机与相干性问题）：
  - 恰好存在 1 个匹配项时自动填入；
  - 存在 0 个匹配项时静态报错；
  - 存在 2 个及以上匹配项时静态报错，禁止按就近原则静默选择，要求调用方通过 `using expr` 显式指定。
- **签名显式性**：`using` 仅允许省略调用点实参，绝不向未声明对应 `using` 参数的外层函数静默透传。
- **类型类与能力的一致性**：纯接口字典（如 `struct Ord(T)`）与能力对象（如 `cap struct Trap`）共用同一 `using` 解析机制。区别仅在于：纯接口字典允许作为顶层纯常量导入，且允许在 `where` 中使用；`cap struct` 禁止全局声明且禁止进入 `where`。

### 3.3 `check where` 与 `Trap` 能力绑定

`check where` 直接建立在 `Trap` 能力之上，不再依赖单独的返回侧 `Comp(Trap, ...)` 类型：

- 含 `check where P` 的函数签名中必须持有 `Trap` 能力参数（通常位于 `using` 段），否则编译器静态拒绝。
- `check where P` 仅接受可执行 `Bool` 表达式或具备经证明一致的 `Decidable` 判定实例的命题。
- 多条 `check where` 在函数体入口按声明顺序脱糖为：

```fun
if !P {
  trap.abort(ContractViolation)
};
```

- 每通过一条 `check where P`，`P` 立即注入后续 `check where`、输出 `where` 与函数体的静态已知上下文。

### 3.4 能力与重数的正交组合

`cap` 标识纯度与权限边界，重数（`0` / `1` / `ω`）标识擦除与所有权边界，二者正交组合：

- **`0`-multiplicity**：编译期类型、常量与 `where` 证明（运行时完全擦除，禁止含 `cap`）。
- **`ω`-multiplicity + `cap`**：可共享或只读能力（如 `Trap`、`Div`、`ReadOnlyDir`、`Logger`），可在同一作用域内多次使用与传递。
- **`1`-multiplicity + `cap`**：独占写权或硬件交接能力（如独占张量缓冲区、DMA 通道、跨隔离域交换内存块），通过线性所有权防止数据竞争并支撑标量与张量单元之间的零拷贝安全交接。

## 4. 类型内核与运行时映射

类型内核采用**纯同伦宇宙与能力宇宙硬隔离**结构，以保证 `Trap.abort -> Never` 等底类型能力操作不破坏逻辑一致性：

- **独立能力宇宙 `Cap`**：所有 `cap struct` 与 `cap (A) -> B` 均属于独立的 `Cap` 宇宙，与纯宇宙（`Prop` / `Type` / `Space n`）互斥，禁止进入 `where`、`comptime`、`Prop` 与 `Path`。
- **纯函数与能力函数分离（`Π` vs `Π_cap`）**：纯函数 `Π` 仅接受纯宇宙参数并产生纯宇宙结果，可参与 `conv` 归约与静态契约；凡参数含 `Cap` 或显式标为 `cap` 的函数均映射为 `Π_cap`（位于 `Cap` 层），其能力原语在 `conv` 中永不展开求值。
- **防逻辑爆炸规则**：在 `0`-multiplicity 证明上下文（`where`、`comptime`、`Prop`）中彻底屏蔽一切 `Cap` 项与 `Π_cap` 调用。`trap.abort(reason) : Never` 仅允许在运行期可执行死分支中消去结果类型，绝不能作为 `0`-multiplicity 证明项构造 `Empty`。

Elaborator 完成纯度检查、闭包捕获检查与 `using` 参数补全后，表层能力结构按以下规则降级至类型内核、运行时 IR 与操作语义层：

| 表层构造 | 类型内核与 Elaborator 表示 | 运行时 IR 表示 | 操作语义与形式证明 |
| :--- | :--- | :--- | :--- |
| 无 `cap` 纯函数 | 纯总 Cubical HoTT 函数 `Π`（位于 `Space n`） | 普通 `RFunc` | 纯确定终止归约；满足 `Trap-Freedom` |
| `using` 纯字典（如 `Ord(T)`） | 补全为显式普通参数 | 普通结构体值参数 | 与普通纯函数一致 |
| `using trap: Trap` | 位于 `Cap` 宇宙的能力令牌，触发函数归为 `Π_cap` | 零大小令牌，形参与实参完全擦除 | 映射至 `Except Trap Value` 与 CEK `trapBubble` |
| `trap.abort(reason)` | 仅在 `Π_cap` 可执行分支合法的底类型原语，禁止进 `0`-重数证明 | 原语中止指令（`.trap reason`） | 步进至 `State.trap` 并沿帧栈冒泡 |
| 外部资源/装饰器 `cap struct` | 位于 `Cap` 宇宙的受控非纯结构体，能力原语在 `conv` 中不可归约 | 普通结构体/句柄值与闭包记录 | 带可观测外部事件的小步语义（LTS） |

内核与运行时均不引入效应行多态、运行时效应处理器派发栈或多重续体。对于所有不含 `Trap` 能力的已验证程序，可在小步操作语义层面证明其绝不步进至 `State.trap`。

## 5. 故障边界与系统层衔接

能力模型将语言层安全规则与更低层系统架构保持一致：

- **隔离域故障边界**：`Trap` 对应轻量隔离域级的不可恢复中止（Fail-Fast），不在语言内引入跨栈异常展开或局部捕获机制。隔离域因 `Trap` 退出后，由外层极小内核整块回收其堆内存、算力与能力槽，并由监督树依据显式持久化检查点执行重启恢复。
- **全栈能力同构**：语言层 `cap struct` 向下可映射至硬件最小能力原语（标量内存边界、外设 DMA 与张量块访存权限），中间与内核能力槽及吊销机制衔接，向上可自然延伸为分布式场景下的密码学能力引用。

## 6. 待决与后续演进事项

以下问题将在后续阶段结合类型内核、运行时与系统原型逐步定案：

1. **非逃逸局部高阶闭包**：为 `Array::map` 等高阶函数确定非逃逸局部回调语法（如 `local cap (A) -> B`）及作用域防逃逸检查规则，使同一高阶函数同时兼容纯回调与捕获能力的回调。
2. **线性能力的表层语法与借用规则**：确定 `1`-multiplicity 线性能力的修饰语法（如 `linear` / `own`）、受控借用形式，以及与底层资源消费原语（`Token` / `consume`）的统一规则。
3. **能力吊销标准抽象**：明确跨隔离域与多租户场景下的低成本能力吊销模式（间接代理或世代号校验）在标准库中的统一封装形式。
4. **样板代码派生机制**：评估是否引入编译期委托与拆包派生机制，以消除能力装饰器方法转发与能力组合包拆解的重复代码。
5. **One-shot 定界续体与可挂起能力（第二代效应系统演进）**：明确并发与协作控制流（如 `Async`、`Yield`、用户态调度）是保持纯状态机与显式消息驱动，还是在现有 `cap struct` 与 `local` 非逃逸闭包之上沿第二代效应系统（词法能力传递式定界处理器）演进。若引入定界续体，须守住以下边界：
  - 以局部词法处理器（`handle`）构造可挂起能力对象，不另起返回侧效应行多态；
  - 仅支持与线性所有权兼容的 One-shot（`1`-multiplicity）定界续体，排除破坏线性资源的 Multi-shot 续体，并明确续体未恢复丢弃时的线性资源安全规则；
  - 区分长期能力与局部短命能力的存活区域，防止局部定界能力逃逸出所属处理器作用域；
  - 操作语义层沿 CEK 显式帧栈扩展定界提示帧（`prompt`），尾恢复型普通能力保持零续体开销。
