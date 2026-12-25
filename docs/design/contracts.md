# Fun 契约系统设计

本文档定义 Fun 语言契约（Contract）系统的目标语法、静态语义、类型内核映射与渐进验证边界。本文档描述目标设计，尚未在当前编译器中实现。

## 1. 设计目标与原则

Fun 契约系统围绕以下六项原则设计：

1. **单一语言世界**：契约、可执行代码与逻辑引理使用同一套纯 ASCII 语法、表达式与运算符，不引入外部规范语言或专用逻辑符号表。
2. **纯度与总停机边界**：参与静态契约判断的表达式必须是纯且确定终止的，禁止包含任何 `cap` 能力类型、依赖能力的函数调用或未证明停机的递归。
3. **零运行时污染**：编译期已确立的契约与证明属于擦除世界（`0`-multiplicity），在降级至运行时中间表示时完全移除，不改变计算结果，不引入运行开销。
4. **能力边界**：编译器必须静态核查 `where`。标准库函数 `assert` 通过显式的 `Trap` 参数执行运行时断言。
5. **可组合与封装隔离**：契约可像普通类型与函数一样抽象并组合到高阶接口与数据结构中；函数默认跨模块不透明，修改私有实现不破坏调用方的既有证明。
6. **默认自动证明**：常见契约义务由编译器自动生成证明项；遇到自动推导覆盖不了的复杂性质时，允许通过局部提示或可复用引理补充，并由极小类型内核独立核查。

## 2. 表层语法

### 2.1 三段参数顺序、统一项列表与 `where`

Fun 将函数、结构体与参数化模块头部参数统一按三段顺序组织：`comptime` -> 普通参数 -> `where`；函数返回列表使用 `RetList`（至少包含一个显式值类型，无需引用返回值名时可省略名称），精化类型与结构体字段使用 `EntryList`（值项均具名）。每条约束以 `where` 引导，默认匿名，支持可选具名 `where name: Expr`。

```ebnf
ParamList     ::= [ ComptimeList ] [ ValueList ] [ WhereList ]
ComptimeParam ::= "comptime" IDENT ":" TypeExpr
ValueParam    ::= IDENT ":" TypeExpr
WhereClause   ::= "where" [ IDENT ":" ] Expr

EntryList     ::= Entry { "," Entry } [ "," ]
Entry         ::= IDENT ":" TypeExpr
                | "where" [ IDENT ":" ] Expr
RetList       ::= RetVal { "," RetVal }
                  [ "," RetWhere { "," RetWhere } ] [ "," ]
RetVal        ::= [ IDENT ":" ] TypeExpr
RetWhere      ::= "where" [ IDENT ":" ] Expr

Attr          ::= "#" "[" AttrItem { "," AttrItem } [ "," ] "]"
AttrItem      ::= IDENT [ "(" [ ArgList ] ")" ]
Function      ::= { Attr } [ "comptime" ] "fun" IDENT
                  "(" [ ParamList ] ")" "->" RetType Block
RetType       ::= "(" RetList ")"
                | TypeExpr

Struct        ::= [ "cap" ] "struct" IDENT [ "(" ParamList ")" ] "{" [ EntryList ] "}"
TypeAlias     ::= "type" IDENT [ "(" ParamList ")" ] "=" TypeExpr
ModuleDecl    ::= "module" IDENT "(" [ ParamList ] ")" "{" { ModuleItem } "}"
ModuleInst    ::= "module" IDENT "=" IDENT "(" [ ArgList ] ")" [ ";" ]
```

语义映射规则：

- **三段参数顺序**：函数、结构体与参数化模块头部参数按 `comptime`（编译期参数）、普通参数（数据输入、纯接口字典与能力对象）、`where`（静态前置契约）三段依次排列。调用点按位置显式传入全部 `comptime` 与普通实参，同时允许后段引用前段参数。
- **输入前置条件**：参数括号内 `where` 段的 `where P` 表示调用方必须满足的前提。多条 `, where` 表示逻辑与（且）。
- **输出后置条件**：返回括号 `-> (r: R, where Q)` 中的 `where Q` 表示函数正常返回时的承诺，作用域覆盖全部输入参数与返回值名；单值无约束返回仍写作 `-> R`。
- **多返回值关系**：返回括号可声明多个具名返回值及其跨值约束，如 `-> (q: u64, r: u64, where r < b, where q * b + r == a)`。
- **精化类型**：单值精化 `(x: T, where P)` 是 `EntryList` 的特例，可用于类型别名、结构体字段与高阶函数类型。
- **类型不变式**：结构体体内的 `where I` 表示该结构体所有合法实例恒成立的跨字段不变式。
- **循环不变式与局部捕获**：在函数式尾递归写法中，循环不变式直接表示为尾递归辅助函数的输入 `where` 约束。函数体内定义的局部嵌套 `fun` 自动捕获外层参数、局部变量以及当前分支已确立的静态 `where` 前提，循环辅助函数只需声明迭代变化的状态变量与循环不变式。
- **匿名与具名约束**：`where P` 与 `where name: P` 语义等价，默认均由编译器自动消解（例如构造结构体时无需手动填写具名 `where` 约束）。具名形式用于自文档化、精准诊断定位（如 `Ord.trans`）或在需要时显式引用对应证明项。为保证文法无歧义，表达式中不支持裸 `expr: Type` 类型标注（需要类型标注时须使用括号或 `let` 绑定）。
- **返回括号消歧与显式值类型**：解析 `-> (...)` 后向前看 1 个记号，若紧跟 `->` 则解析为返回函数类型（如 `-> (x: u64) -> R`），否则解析为返回列表 `RetList`。返回列表必须显式包含至少一个值类型（不隐式补 `unit`）；无需在 `where` 中引用返回值名时可省略绑定名，如纯引理写作 `-> (unit, where P)`。
- **或与分支**：多条 `, where` 仅表示“且”；“或”与分情况约束直接写在单条 `where` 内部，使用普通 `||`、`if` 或 `match`。

### 2.2 `fun` 与 `comptime` 分层

Fun 仅区分可执行函数与纯编译期函数：

| 声明形式 | 运行时存在性 | 典型用途 |
| :--- | :--- | :--- |
| `fun` | 可执行 | 业务函数、返回 `bool` 的可执行谓词 |
| `comptime fun` | 完全擦除 | 类型构造器、逻辑谓词、数学引理 |

函数参数同样支持 `comptime` 修饰（如 `comptime T: Type`），统一表达泛型类型参数与编译期常量参数。

### 2.3 表达式与批量约束

契约完全复用普通 Fun 表达式与标准库高阶函数，不新增专用逻辑运算符：

- **常规运算**：`&&`（与）、`||`（或）、`!`（非）、`==`、`!=`、`<`、`<=`、`>`、`>=`、`if`、`match`。
- **有限序列批量约束**：使用标准库函数 `all_of` 与 `any_of`，统一接受容器（直接传入元素值，如 `all_of(xs, |x| x != target)`）或区间（需要索引对齐时传入 `0..len`，如 `all_of(0..len, |i| ...)`）。它们可以参与静态证明，也可以在运行时求值并将布尔结果传给 `assert`。
- **无限域与泛型定律**：无法枚举遍历的通用定律直接在 `where` 中以函数类型或精化类型表达：
  - 通用条件定律写作 `where (x: T, where P) -> Q`（或具名 `where law: (x: T, where P) -> Q`）；
  - 存在性约束在需要暴露具体见证或见证唯一时写作精化类型 `(k: T, where P)`；当存在多个可能见证且需作为 `Prop` 放进 `where` 时，使用标准库命题截断函数 `some((x: T, where P))`。

### 2.4 典型示例

```fun
// 1. 算术契约与除零、溢出消除
fun safe_div(a: u64, b: u64, where b != 0)
  -> (r: u64, where r <= u64::MAX / b, where r * b <= a, where a - r * b < b)
{
  a / b
}

// 2. 多返回值与跨返回值约束
fun div_mod(a: u64, b: u64, where b != 0)
  -> (
    q: u64,
    r: u64,
    where q <= u64::MAX / b,
    where r < b,
    where q * b <= u64::MAX - r,
    where q * b + r == a,
  )
{
  (a / b, a % b)
}

// 3. 精化类型与跨字段结构体不变式
type NonZero = (x: u64, where x != 0)

struct Range {
  lo: u64,
  hi: u64,
  where lo <= hi,
}

// 4. 跨多参数区间约束（使用 all_of 与 if，无专用逻辑符号）
fun copy_range(
  src: Array(u64),
  src_lo: u64,
  dst: Array(u64),
  dst_lo: u64,
  len: u64,
  where src_lo <= src.len(),
  where len <= src.len() - src_lo,
  where dst_lo <= dst.len(),
  where len <= dst.len() - dst_lo,
) -> (
  out: Array(u64),
  where out.len() == dst.len(),
  where all_of(0..len, |i| out[dst_lo + i] == src[src_lo + i]),
  where all_of(0..dst.len(), |i|
    if i < dst_lo || i >= dst_lo + len { out[i] == dst[i] } else { true }
  ),
) {
  ...
}

// 5. 带定律的全序接口（具名 where）、动静两栖谓词与二分查找
struct Ord(comptime T: Type) {
  le: (a: T, b: T) -> bool,
  where refl:  (x: T) -> le(x, x),
  where anti:  (x: T, y: T, where le(x, y), where le(y, x)) -> x == y,
  where trans: (x: T, y: T, z: T, where le(x, y), where le(y, z)) -> le(x, z),
  where total: (x: T, y: T) -> le(x, y) || le(y, x),
}

#[unfold]
comptime fun is_perm(comptime T: Type, a: Array(T), b: Array(T)) -> Prop {
  to_bag(T, a) == to_bag(T, b)
}

module Sort(comptime T: Type, ord: Ord(T)) {
  #[unfold]
  fun is_sorted(xs: Array(T)) -> bool {
    all_of(0..xs.len(), |i| all_of(i + 1..xs.len(), |j| ord.le(xs[i], xs[j])))
  }

  fun sort(
    xs: Array(T),
  ) -> (r: Array(T), where is_sorted(r), where is_perm(T, xs, r)) {
    ...
  }

  fun binary_search(
    xs: Array(T),
    target: T,
    where is_sorted(xs),
  ) -> (
    r: Option(u64),
    where match r {
      Some(i) => i < xs.len() && xs[i] == target,
      None    => all_of(xs, |x| x != target),
    },
  ) {
    ...
  }
}
```

## 3. 静态语义与 Elaborator 规则

### 3.1 显式参数传递与参数化模块展开

- 调用带有 `comptime` 参数的函数时，所有 `comptime` 实参均按位置显式传入，Elaborator 不执行 `comptime` 类型实参推断或隐式上下文查找。
- 纯接口字典（如 `ord: Ord(T)`）作为普通参数显式传入，允许在 `where` 契约中使用；能力对象禁止进入 `where`（详见 `capabilities.md`）。
- 共享同一组 `comptime` 参数或纯接口字典的函数与谓词可组织在参数化 `module` 内。Elaborator 在定义处将模块内声明提升为带前缀参数的顶层函数并完成一次性独立验证；调用方通过 `module M = Target(args...)` 显式实例化一次后，即可通过 `M::f(...)` 复用绑定前缀。
- 跨纯度通用容器使用 `comptime T: AnyType`，Elaborator 通过对显式类型实参的正向类型查表确定其纯度索引 `Purity`，无需统一化搜索。

### 3.2 `bool` 到 `Prop` 的单向提升与相等语义

- 在期望类型为 `Prop`（即 `where` 内部）的位置，任何 `b : bool` 表达式单向隐式提升为命题 `b == true`。
- 不允许将一般 `Prop` 反向隐式转换为 `bool`。
- 在 `Prop` 语境下，`==` 统一表示类型论中的路径相等（`Path`），对任意 `T : Type` 的值均合法；不将类型级相等 `T1 == T2` 直接作为 `Prop` 约束（如需使用则单独做命题截断）。
- 禁止将未证明定律的用户自定义 `Eq` 实例自动桥接为 `Path` 相等，以保证逻辑一致性。

### 3.3 依赖逻辑与（`&&`）与区间上下文

- 在 `Prop` 语境下，检查 `P && Q` 时按从左到右顺序进行：先检查 `P`，再将 `P` 作为已知前提加入局部上下文后检查 `Q`。因此 `i < xs.len() && xs[i] == target` 中的数组索引可直接利用左侧条件消解越界义务。
- 检查 `all_of(lo..hi, |i| P)` 与 `any_of(lo..hi, |i| P)`（含特例 `0..n`）时，回调参数 `i` 自动携带 `lo <= i && i < hi` 的上下文前提。

### 3.4 精化类型的展平、透传投影与双向打包/拆包

类型内核不包含通用子类型（subtyping）关系。精化类型的组合性与易用性由表层 Elaborator 的四条确定性规则提供：

1. **结构精化默认展平**：嵌套的单值结构精化（如 `(n: (x: T, where P), where Q)`）在精化阶段展平为单层 `(n: T, where P[n/x], where Q)`，使同源嵌套精化与等价扁平精化在内核中定义相等（包括作为容器元素类型时直接互换）。展平仅作用于结构精化记录，**不穿透具名 `struct`**，以维持名义类型封装。
2. **单值精化透传字段投影**：当单值精化的底层类型为结构体（如 `d: (m: Meter, where m.val > 0)`）时，允许直接通过 `d.val` 访问底层结构体字段；Elaborator 先按单值精化拆包并注入精化证明至上下文，再执行底层字段投影。
3. **隐式拆包（消除）**：当表达式 `e` 具有单值精化类型 `(x: T, where P)` 而期望类型为 `T` 时，Elaborator 自动投影其值分量 `e.val`，并将 `e.proof : P[e.val/x]` 注入当前上下文供后续契约证明使用。
4. **隐式打包（引入）与重打包兜底**：当表达式 `e` 具有类型 `T` 而期望类型为 `(x: T, where P)` 时，Elaborator 自动构造依赖对 `(e, ?goal)`，并生成 `0`-multiplicity 证明义务 `?goal : P[e/x]`。对于约束顺序不同（逻辑等价但内核非定义相等）或泛型精化别名延迟实例化产生的嵌套 `Sigma`，Elaborator 通过“沿精化链拆包收集全部事实 -> 按目标精化重新打包”统一桥接。

若 `f()` 的返回类型为 `(x: u64, y: u64, where x != y)`，则 `let p = f();` 中的 `p` 保留完整的返回类型，字段投影 `p.x` 和 `p.y` 的类型均为 `u64`，后续证明可使用约束 `p.x != p.y`。

Elaborator **不执行**容器类型的自动协变转换（例如不将 `Array(NonZero)` 自动视为 `Array(u64)`），以保持类型检查的可预测性与内核简洁性。

### 3.5 展开控制

为避免大型项目中正规化器或自动求解器发生展开爆炸，并保护声明级增量缓存与模块化封装：

- 函数（含普通 `fun` 与 `comptime fun`）默认跨模块不透明（opaque），外部模块仅可见其签名与 `where` 契约，不可展开其函数体实现。
- 需要跨模块按定义体展开参与规约或契约证明的函数（如 `is_even`、`is_sorted`、`is_perm`），通过 `#[unfold]` 显式声明（每组 `#[...]` 属性须独占一行，后接换行）。
- 数学引理与一般业务实现保持默认不透明，避免调用方证明耦合私有实现细节。

### 3.6 定宽整数算术契约

目标语言中，默认定宽整数运算（如 `u64` 的 `+`、`-`、`*`）与 `/` 一致，均通过前置 `where` 契约排除溢出与下溢（例如 `+` 要求 `a <= u64::MAX - b`，`-` 要求 `b <= a`，`*` 要求 `b == 0 || a <= u64::MAX / b`）。不需要静态防溢出证明时，可使用标准库纯函数（`checked_add`/`saturating_add`/`wrapping_add`/`overflowing_add`）或新类型包装器 `Wrapping<T>` 与 `Saturating<T>`；需要在失败时中止的场景由调用方显式调用 `trap.assert(...)`。由此，普通标准库不包含任何 `Trap` 路径，且契约与可执行代码共享同一无溢出算术语义，漏写防溢出前提的算术规约会在静态检查阶段被直接拒绝。

## 4. 类型内核映射与运行时擦除

Fun 的目标类型内核基于直谓笛卡尔立方类型论（Cubical HoTT / cooltt 路线）与重数擦除机制。所有契约表层语法均为内核原语的薄层映射，不引入额外公理或独立逻辑内核：

| 表层构造 | 类型内核表示 | 运行时 IR 表示 |
| :--- | :--- | :--- |
| `Type` | 0-截断集合宇宙 `hSet`（位于同伦宇宙 `Space` 内；前端自动合成基础类型、容器、结构体、函数、商类型与 `Prop` 的 `isSet` 证据） | 完全擦除 |
| `Prop` | `hProp`（至多只有一个路径等价证明的类型） | 完全擦除 |
| 参数中的 `where P` | 隐式 `0`-multiplicity 证明参数 `(0 _ : P)`，要求 `P : hProp` | 完全擦除 |
| 返回/精化中的 `(x: T, where P)` | 依赖对 `Sigma (x: T), 0 (P x)`，要求 `P : hProp` | 仅保留值分量 `x` |
| 结构体中的 `where I` | 带 `0`-multiplicity 证明字段的依赖记录 | 仅保留运行时字段 |
| `comptime fun` | `0`-multiplicity 纯总函数 | 完全擦除 |
| 编译期引理调用与 `comptime { ... }` 块 | 零重数的局部证明项 | 完全擦除 |
| 返回 `(unit, where P)` 的运行时调用 | 正常返回时将证明分量引入后续上下文 | 擦除证明，保留求值和中止行为 |
| `where` 中的值级 `==` | `hSet` 值上的 Cubical `Path` 相等（自动为 `hProp`） | 完全擦除 |
| `where` 中的一般 `P \|\| Q` | 命题截断析取（`hProp` HIT） | 完全擦除 |
| `some(A)` | 命题截断（`hProp` HIT） | 完全擦除 |

说明：表层语言隐藏区间 `I`、`coe`、`hcom` 与 `hSet`/`hProp` 等立方原语，由前端在降级至中端 Cubical HoTT 内核时统一完成映射。表层 `Type` 降级为纯宇宙 `U(Pure)`（内核 `hSet`，完整高阶同伦宇宙为 `Space`），受控非纯能力宇宙 `Cap` 对应 `U(Impure)` 且不参与 `Path` 相等与 `where`；契约约束限定在 `Prop`（`hProp`）上，确保任意 `T : Type` 的值级 `Path` 相等自动满足 `hProp`，并在比较精化值时可依据证明无关性忽略证明分量；由于 `Type`（`hSet`）宇宙自身位于 `Space 1` 且是 1-groupoid 而非 `hSet`，`where` 中的 `==` 仅直接作用于值级相等，类型级相等不直接作为 `hProp` 约束。

## 5. 证明消解与诊断

### 5.1 三层渐进自动化

Fun 采用“自动消解为主、局部提示与引理兜底、小内核终审”的验证架构：

1. **自动消解层（默认）**：编译器内置面向线性算术、相等性闭合、上下文假设匹配以及 `all_of`/`any_of` 性质的决策过程，自动构造内核可核查的证明项。日常代码只需编写 `where` 契约，无需手写证明。
2. **局部提示与定律调用层**：可以在语句位置调用具名定律（如 `ord.anti(cur, target);`），也可以在 `comptime { ... }` 中组织局部证明。编译器检查前提，在后续词法作用域内使用结论，并擦除编译期证明。
3. **可复用引理层**：对于需要归纳法或商类型路径构造的基础定律（如排序排列不变性、标准库数据结构定律），编写默认不透明的 `comptime fun` 引理沉淀至标准库。在函数体语句位置调用引理时，与具名定律遵循同一 `0`-multiplicity 擦除规则，其输入 `where` 前提由当前上下文自动匹配消解，输出 `where` 结论注入后续上下文。

无论证明项由编译器自动合成还是由引理构造，最终均须通过 Fun 的极小类型内核完成独立核查。

### 5.2 诊断与责任归属

验证失败的诊断信息须满足三项工程约束：

- **源码级定位**：所有报错必须映射回原始 Fun 源码位置与原始标识符，禁止暴露底层 de Bruijn 索引或内核临时变量名。
- **明确责任归属（Blame）**：明确区分调用方违约（未满足被调函数的输入 `where`）、实现方违约（未满足自身的输出 `where`）、不变式破坏（构造结构体时未满足字段 `where`）与高阶回调违约。
- **失败归因清晰**：在自动消解失败时，准确指出具体失败的 `where` 项（若具名则直接报出约束名，如 `Ord.trans`）及当前已知上下文前提；条件允许时提供反例赋值，区分“契约本身不成立”与“自动化能力不足”。

## 6. `Trap` 断言与静态契约

`where P` 声明静态证明义务。若无法证明，编译器报告错误，不自动插入运行时检查。普通标准库不包含会触发 `Trap` 的函数；所有运行时中止操作统一收口到 `Trap` 能力自身（`trap.abort` 与 `trap.assert`）。需要检查外部输入并在失败时中止时，程序可在调用点显式使用 `trap.assert`。

```fun
fun Trap.assert(self: Trap, cond: bool) -> (unit, where cond) {
  if cond {
    ()
  } else {
    self.abort(ContractViolation)
  }
}
```

`trap.assert` 通过返回契约提供证明，无需专用关键字或特殊编译规则。调用方必须持有 `Trap` 能力并传入可执行的布尔值。一般的 `Prop` 不能隐式转换为 `bool`。

- 条件为真时，分支事实证明 `cond == true`，调用返回带有该证明的 `unit`。
- 条件为假时，`self.abort` 中止程序。该路径不返回证明，也不能在纯证明中使用。
- 只有正常返回后的路径可以使用结论。若断言仅在某一分支执行，其他路径不能直接使用该事实。对可变状态的检查只约束求值时的结果。

例如，二分查找要求调用方证明输入有序。检查外部数组时，调用方先通过 `trap.assert` 执行谓词，再使用同一个排序字典调用二分查找。

```fun
fun binary_search_checked(
  comptime T: Type,
  xs: Array(T),
  target: T,
  ord: Ord(T),
  trap: Trap,
) -> Option(u64) {
  module S = Sort(T, ord);
  trap.assert(S::is_sorted(xs));
  S::binary_search(xs, target)
}
```

第 2.4 节的 `is_sorted` 对有序输入逐对比较元素。长度为 n 的数组需要 n(n − 1)/2 次比较，远多于二分查找本身。若调用方已有有序性证明，可以直接调用 `binary_search`。

编译器只擦除断言的证明分量和零大小权限令牌。即使程序没有使用返回的 `unit`，也必须保留条件求值和失败时中止的语义。能力调用本身不能出现在 `where` 中。

## 7. 待决与后续演进事项

以下问题将在后续阶段结合类型内核与标准库实践逐步定案（在相关规则定案前，编译器须保持红线：禁止无停机证明的递归与未受控可变状态进入纯函数与 `where` 契约）：

1. **非结构递归的终止度量**：为非结构递减的递归函数（如递增索引的尾递归循环）确定递减度量语法（如函数体内的 `decreases expr;`）与良基归纳降级规则。
2. **可变状态与线性能力模型**：明确通过线性所有权（`1`-multiplicity）建模原地更新与独占能力的具体语法及借用规则，或评估是否引入受控可变引用及其对应的帧条件与前值表示。
3. **能力操作的逻辑层规约边界**：明确带能力函数（如持有 `Trap` 或外部资源能力）与纯静态契约之间的规约接口，使上层契约在需要时可表达前置条件与不触发 `Trap` 的条件性质（能力系统设计见 `capabilities.md`）。
4. **复杂谓词的规范与实现等价绑定**：当同一谓词的高效运行实现与简洁数学定义分离时，提供规范与实现的等价绑定机制。
5. **引理体内的证明构造语法**：细化 `comptime fun` 引理体中显式归纳与商类型路径构造的表达形式，以及自动消解失败时显式提供具名 `where` 证明项的写法。
