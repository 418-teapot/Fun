# Fun 语言参考

本文档描述 Fun 语言当前支持的语法、静态规则、求值规则与命令行用法。

## 1. 程序结构

一个 Fun 程序由一个或多个顶层声明组成，支持类型别名 `type` 与函数 `fun` 交错声明。

最后一个声明必须是入口函数 `main`。`main` 不接受 `comptime` 参数、`where` 契约或纯值参数，可声明 `Trap` 能力参数，返回类型为任意定宽整数类型或其精化类型（底层类型为 `u8`/`u16`/`u32`/`u64`/`s8`/`s16`/`s32`/`s64`）。

```text
fun add_half(a: u64, b: u64) -> u64 {
  wrapping_add(a, b / 2)
}

fun main() -> u64 {
  let x: u64 = 10;
  let x: u64 = add_half(x, 6);
  wrapping_add(x, 29)
}
```

## 2. 词法

- **空白与注释**：空格、制表符和换行分隔记号。`//` 引导单行注释，持续到行尾。不支持块注释。
- **关键字**：语言保留 9 个关键字——`fun`、`type`、`let`、`true`、`false`、`if`、`else`、`comptime`、`where`。其他常见名称（如 `u8`/`u16`/`u32`/`u64`、`s8`/`s16`/`s32`/`s64`、`bool`、`unit`、`never`、`Type`、`Trap`、`main`、`unfold`、`wrapping_add`、`wrapping_sub`、`wrapping_mul`）都是普通标识符。
- **标识符**：以英文字母或 `_` 开头，后接零或多个英文字母、数字或 `_`。
- **整数字面量**：十进制整数，支持在整数字面量前使用 `-` 表示负字面量（如 `-128`，其中 `-0` 数值等价于 `0`）；不支持类型后缀、进制前缀或数字分隔符。`-` 在前缀位置仅允许直接修饰整数字面量，通用一元 `-` 表达式会触发语法错误。
- **符号**：`(` `)` `{` `}` `[` `]` `#` `:` `,` `;` `.` `=` `->` `+` `-` `*` `/` `%` `==` `!=` `<` `<=` `>` `>=` `!` `&&` `||`。未识别字符、单个 `&` 或单个 `|` 会触发词法错误。

## 3. 语法

```ebnf
Program   ::= Decl { Decl }
Decl      ::= TypeAlias | Function
TypeAlias ::= "type" IDENT [ "(" [ Params ] ")" ] "=" TypeExpr
Function  ::= { Attr } "fun" IDENT "(" [ Params ] ")" "->" TypeExpr Block
Attr      ::= "#" "[" AttrItem { "," AttrItem } [ "," ] "]"
AttrItem  ::= IDENT [ "(" [ ArgList ] ")" ]
Params    ::= Param { "," Param } [ "," ]
Param     ::= "where" Expr
            | [ "comptime" ] IDENT ":" TypeExpr
TypeExpr  ::= "(" [ IDENT ":" ] TypeExpr { "," "where" Expr } [ "," ] ")"
            | "(" TupleItems [ "," ] ")"
            | Expr
TupleItems ::= TupleItem "," TupleItem { "," TupleItem }
TupleItem  ::= "where" Expr | [ IDENT ":" ] TypeExpr

Block     ::= "{" BlockBody "}"
BlockBody ::= "let" Pat [ ":" TypeExpr ] "=" Expr ";" BlockBody
            | Expr ";" BlockBody
            | Expr
Pat       ::= IDENT
            | "(" Pat "," Pat { "," Pat } [ "," ] ")"

Expr      ::= Or
Or        ::= And { "||" And }
And       ::= Cmp { "&&" Cmp }
Cmp       ::= Sum [ ( "==" | "!=" | "<" | "<=" | ">" | ">=" ) Sum ]
Sum       ::= Mul { ( "+" | "-" ) Mul }
Mul       ::= Unary { ( "*" | "/" | "%" ) Unary }
Unary     ::= "!" Unary
            | "-" INT_LIT
            | Postfix
Postfix   ::= Atom { "." ( IDENT "(" [ ArgList ] ")" | INT_LIT ) }
IfExpr    ::= "if" Expr Block "else" ( IfExpr | Block )
Atom      ::= INT_LIT
            | "true"
            | "false"
            | IfExpr
            | "(" ")"
            | "(" Expr ")"
            | "(" Expr "," Expr { "," Expr } [ "," ] ")"
            | IDENT "(" [ ArgList ] ")"
            | IDENT
ArgList   ::= Arg { "," Arg } [ "," ]
Arg       ::= TypeExpr | Expr
```

语法规则补充：

- **优先级与结合性**：从低到高依次为 `||`（左结合）、`&&`（左结合）、比较运算 `==`/`!=`/`<`/`<=`/`>`/`>=`（非结合，禁止链式写法如 `1 < 2 < 3`）、`+`/`-`（左结合）、`*`/`/`/`%`（左结合）、一元 `!` 与负字面量 `- INT_LIT`（前缀右结合）、后缀 `.method(...)` 与 `.0`（左结合）。圆括号可以改变结合顺序。
- **条件表达式**：`if cond { ... } else { ... }` 是表达式，分支必须用花括号包裹且必须带 `else`；`else` 后可直接接 `if` 组成 `else if` 链。
- **代码块与绑定**：代码块包含零或多个以 `;` 结尾的 `let` 绑定或表达式语句，末尾必须跟一个不带分号的表达式作为结果。`let` 绑定支持单变量与嵌套元组解构模式（如 `let (a, b) = expr;`、`let ((x, y), flag) = entry;`），右侧类型可推断时可省略 `: TypeExpr`（不支持单元素元组 `(x,)` 与空模式 `()`）。`let` 绑定不能嵌套在表达式内部。
- **声明属性**：属性写作 `#[...]`，仅可用于 `fun` 声明（不可用于 `type`），支持多组叠加及组内逗号分隔（空 `#[ ]` 报语法错误）；每组 `#[...]` 之后必须换行（不得与下一组属性或 `fun` 写在同一行）。
- **元组与列表分隔**：参数列表、属性项列表、元组类型/字面量/模式与调用实参列表都支持可选的尾随逗号；元组类型、字面量与模式至少需要 2 个值项，不支持单元素元组 `(T,)` 或 `(e,)`。

## 4. 静态规则

程序运行前会依次完成以下检查，遇到首个错误即停止并报告位置。

- **参数段顺序**：函数参数要求 `comptime` 参数位于最前，之后的普通参数（含 `Trap`）与 `where P` 契约可自由交错；每条 `where P` 仅可使用纯布尔表达式（禁止包含 `Trap` 能力），且仅可引用此前已声明的参数与前置 `where` 证明。
- **类型与多态**：内置预置类型包括 8 种定宽整数（无符号 `u8`、`u16`、`u32`、`u64`，有符号 `s8`、`s16`、`s32`、`s64`）、`bool`、`unit`、`never`（均属于 `Type`）、`Type` 与能力类型 `Trap`。所有值类型（`Type`）统一由底层数据形状与零开销编译期约束子句集合组成：
  - **类型别名**：`type Name = T` 与 `type Name(comptime ..., where ...) = T` 声明纯编译期透明类型别名，参数仅限 `comptime` 与 `where`，定义体须为纯 `Type`（禁止 `Trap`），不可命名为 `main`，也不可用作运行期值。
  - **匿名元组与精化**：支持匿名元组 `(T0, T1, ...)`（保留值嵌套，`(A, B, C)` 与 `(A, (B, C))` 相互区分）、单值多约束精化 `(x: T, where P1, where P2, ...)` 以及带可选字段名与交错/尾随约束的元组 `(x: u64, where x != 0, y: u64, where y < x)`。字段名仅用于 `where` 作用域（匿名元组仅支持位置投影 `.0`/`.1`/...，不支持具名字段投影）。
  - **类型定义相等**：内核对约束子句集合按双向包含判等，因此叠加约束、分量约束与整体约束、以及不同顺序或重复的 `where`/`&&` 子句在内核中定义相等，例如 `(NonZero, NonZero)`、`(x: u64, y: u64, where y != 0, where x != 0)` 与泛型实例化 `(A, A)[A := NonZero]` 完全等价。
  - `comptime` 参数类型可为 `Type`、定宽整数、`bool`、`unit`、`never` 或由它们组成的纯类型，禁止将 `Trap` 用作 `comptime` 参数类型或元组字段；普通参数与 `let` 绑定类型可为属于 `Type` 的纯类型或 `Trap`，并可依赖此前声明的 `comptime` 参数；辅助函数的返回类型必须是属于 `Type` 的纯类型。禁止将 `Trap` 变量用于期望纯值的位置，也禁止在类型、`where` 或 `comptime` 实参位置使用 `Trap` 变量或调用需要 `Trap` 的函数。
- **整数字面量检查**：整数字面量不设默认回退类型，仅在存在目标整数类型上下文时通过双向检查确定类型（如 `let` 标注、参数/返回类型、或二元运算另一侧已确定的整数类型），并静态校验字面量落在目标类型的精确值域内（无符号 $[0, 2^w - 1]$，有符号 $[-2^{w-1}, 2^{w-1} - 1]$）；缺少类型上下文或越界均触发静态错误。
- **契约与精化**：
  - `a + b`、`a - b`、`a * b` 为防溢出纯算术运算，要求两侧为同一整数类型并静态证明不溢出，验证通过后降级为对应的零开销回绕原语：
    - 无符号：`a + b` 要求 `a <= wrapping_sub(MAX, b)`（常量折叠如 `x + 1` 要求 `x <= MAX - 1`）；`a - b` 要求 `b <= a`；`a * b` 要求 `b == 0 || a <= MAX / b`（常量如 `x * 2` 要求 `x <= MAX / 2`）；
    - 有符号：`a + b` 要求 `if b >= 0 { a <= wrapping_sub(MAX, b) } else { a >= wrapping_sub(MIN, b) }`；`a - b` 要求 `if b >= 0 { a >= wrapping_add(MIN, b) } else { a <= wrapping_add(MAX, b) }`（其中 `0 - x` 化简为 `x != MIN`）；`a * b` 要求 `b == 0 || (if b == -1 { a != MIN } else { wrapping_mul(a, b) / b == a })`（常量如 `x * -1` 要求 `x != MIN`，`x * 2` 要求 `x >= MIN / 2 && x <= MAX / 2`，`x * -2` 要求 `x >= MAX / -2 && x <= MIN / -2`）；
  - `a / b` 与 `a % b` 为纯除法/余数运算，要求两侧为同一整数类型：无符号整数静态要求证明 `b != 0`；有符号整数同时静态要求证明 `b != 0` 与 `a != MIN || b != -1`（支持 `b != -1`、`a != MIN` 或合取/析取前提）；
  - 函数参数的 `where P` 由编译器在调用点自动查找证明填入，调用方无需传入证明实参；
  - 证明可来自编译期常量折叠（如 `2 != 0`）、参数 `where`、`if` 条件分支路径前提（含 `!(a == b)`、`!(a != b)`、`!(a < b)`、`!(a <= b)`、`!!c` 的自动归约）、精化局部变量的证明分量，以及 `trap.assert(cond)` 拆包后的后续上下文；
  - 编译器对定宽整数比较、区间约束、无符号余数上界（`a % b < b`）、防溢出算术（含 `a + b`/`a - b`/`a * const` 与 `wrapping_add`/`wrapping_sub`）、`&&`/`||`/条件分支目标以及不可达矛盾分支自动求解线性整数算术证明，并基于局部整数等式前提对纯表达式与纯函数调用执行等式替换与同余证明；
  - 期望带约束类型时，检查模式自动按底层类型校验并补齐证明打包；强/弱精化之间及精化到裸底层类型之间按上下文证明自动转换；对非元组精化值 `.0` 拆包取底层值；对元组值 `.k` 按位置投影并在推断模式下自动保留仅涉及第 `k` 字段的精化子句；
  - `let (a, b) = expr;` 仅求值右侧表达式一次，将跨字段约束保留在隐藏绑定中供后续证明使用，同时为每个解构变量保留其单字段精化类型；同一模式内禁止重复绑定名；
  - 块内语句 `expr; rest` 要求 `expr` 为 `unit`、`(unit, where P)` 或 `never`；对 `(unit, where P)` 会保留求值顺序并把证明 `P` 注入 `rest` 的作用域。
- **`Trap` 能力方法**：`Trap` 值仅支持 `trap.abort()`（返回 `never`，可按需转换为任意非能力期望类型）与 `trap.assert(cond)`（要求纯 `bool` 条件，返回 `(unit, where cond)`），二者均禁止出现在纯函数或编译期/类型/`where` 语境中。
- **条件、比较与逻辑检查**：`if` 条件与 `!`、`&&`、`||` 操作数必须为 `bool`；`if` 两分支类型必须可转换一致（`never` 分支可适配另一分支类型）且禁止返回 `Trap` 能力类型；`==`、`!=`、`<`、`<=`、`>`、`>=` 接受两个相同定宽整数类型的操作数并返回 `bool`（禁止跨整数类型混用）。
- **编译期与运行期隔离**：`comptime` 参数仅可在类型注释、`where` 契约或调用点的 `comptime` 实参位置使用，禁止出现在运行期表达式中。
- **唯一命名**：顶层函数与类型别名共享命名空间，名称不能重复，且不能重定义内置函数 `wrapping_add`、`wrapping_sub`、`wrapping_mul`。同一个函数或类型别名的参数名、同一元组内的字段名、以及同一 `let` 模式内的绑定名均不能重复。
- **作用域与遮蔽**：函数内只能访问本函数参数与此前定义的局部变量。内层 `let` 可以与外层变量同名，并遮蔽外层变量；局部绑定也可遮蔽 `Type`、定宽整数、`bool`、`unit`、`never`、`Trap` 等预置类型名称。
- **`let` 初始化顺序**：在 `let x: T = v; body` 中，编译器先检查 `v`，再把 `x` 加入 `body` 的作用域。`v` 不能引用正在定义的 `x`。
- **调用与递归规则**：函数只能调用定义在它之前的顶层函数、内置函数，或声明了 `#[decreases(expr)]` 的自身；不支持前向调用、互递归与未标注 `#[decreases(expr)]` 的自递归。所有非 `where` 形参的调用实参均按位置显式传递，数量须与目标函数显式形参数一致；`wrapping_add(a, b)`、`wrapping_sub(a, b)` 与 `wrapping_mul(a, b)` 各接受 2 个相同定宽整数类型的实参。
- **属性、展开与终止度量**：当前支持无参属性 `#[unfold]` 与单表达式参数属性 `#[decreases(expr)]`；未知属性、重复属性、为 `#[unfold]` 附加括号参数（含 `#[unfold()]`）、为 `#[decreases]` 缺少/多余参数或传入纯类型参数、将 `#[unfold]` 与 `#[decreases(expr)]` 组合使用，或将任一属性用于需要 `Trap` 能力的函数均会静态报错。`#[unfold]` 允许纯函数在编译期规范化与类型转换检查中展开其定义体；`#[decreases(expr)]` 要求度量表达式 `expr` 为纯表达式（禁止引用能力与自身递归调用）且具有无符号定宽整数底层类型，并在函数体每次自递归调用点静态证明新实参下的度量严格小于当前度量。
- **入口限制**：`main` 不能出现在非末尾位置，不能声明为 `type` 别名，不能使用 `#[decreases(expr)]`，不能声明 `comptime` 参数、`where` 契约或纯值参数（可声明 `Trap` 参数），且返回类型必须是底层为定宽整数的类型。

## 5. 求值规则

程序从 `main` 开始执行，严格按**从左到右**的顺序求值：

1. `let x: T = v; body` 先求值 `v`，将结果绑定到 `x`，再求值 `body`；`expr; body` 先求值 `expr`，再求值 `body`。`Trap` 绑定、`comptime` 参数与 `where` 证明在擦除降级至运行时前完全擦除。
2. `wrapping_add(a, b)`、`wrapping_sub(a, b)`、`wrapping_mul(a, b)`、`a + b`、`a - b`、`a * b`、`a / b`、`a % b` 以及比较运算 `a == b`、`a != b`、`a < b`、`a <= b`、`a > b`、`a >= b` 均先求值左操作数，再求值右操作数。
3. `if cond { t } else { e }` 先求值 `cond`，仅求值命中的分支；`a && b` 与 `a || b` 短路求值，左操作数已决定结果时不求值右操作数。
4. `f(a, b)` 从左到右依次求值全部值实参，再进入 `f` 的函数体。

运算与中止规则：

- **`wrapping_add(a, b)` / `wrapping_sub(a, b)` / `wrapping_mul(a, b)`**：按目标整数位宽执行补码回绕加/减/乘法（例如 `u8` 上 `wrapping_add(255, 1)` 结果为 `Value.u8 0`），永不触发中止。
- **`a + b` / `a - b` / `a * b`**：静态验证防溢出契约后按目标位宽补码算术执行，零运行期开销。
- **`a / b` / `a % b`**：按目标整数位宽与符号性执行向零截断整除与余数；运行时仍对除零保留 `Trap.divideByZero` 防护、对有符号 `MIN / -1` 与 `MIN % -1` 保留 `Trap.overflow` 防护。
- **`trap.abort()` 与 `trap.assert(cond)`**：`trap.abort()` 直接触发 `Trap.contractViolation`；`trap.assert(cond)` 先求值 `cond`，为 `true` 时返回 `()`，为 `false` 时触发 `Trap.contractViolation`。当参考解释器执行递归调用超过默认调用栈深度上限（`1000000`）时，同样返回 `Trap.contractViolation`。
- **中止传播**：任意子表达式、实参或被调函数触发 `Trap` 时，程序立刻停止后续求值，并将对应的 `Trap` 作为最终结果返回。

## 6. 命令行工具

可执行文件 `fun` 接受单个 `.fun` 文件路径（路径不能以 `-` 开头）：

| 命令 | 作用 |
| --- | --- |
| `fun <file.fun>` | 编译并运行程序。成功或触发中止时向标准输出打印 `Value.<ty> <n>`（如 `Value.u64 42`、`Value.s8 -64`）、`Trap.contractViolation`、`Trap.divideByZero` 或 `Trap.overflow`（退出码 `0`）；出错时向标准错误打印诊断信息（退出码 `1`）。 |
| `fun --dump-ast <file.fun>` | 执行词法与语法分析，打印语法树。 |
| `fun --dump-ir <file.fun>` | 执行静态检查，打印中间表示。 |
| `fun --verify-diagnostics <file.fun>` | 核对源码中的期望错误注释与实际报错是否一致。 |

### 诊断格式

所有编译错误按单行输出到标准错误：

```text
<line>:<col>: <lex|parse|elab|core|lower> error: <message>
```

行号与列号均从 `1` 开始计数。

### 诊断校验注释

使用 `--verify-diagnostics` 时，在注释中标注期望错误：

- `// expected-error {{<text>}}`：期望当前行报错，且诊断信息包含 `<text>`。
- `// expected-error@+N {{<text>}}`：期望下方第 `N` 行报错（`N >= 1`）。
- `// expected-error@-N {{<text>}}`：期望上方第 `N` 行报错（`N >= 1`）。

每个期望错误必须与实际错误一一对应，漏报或多报均视为失败。

### 示例

`trap.assert` 失败触发的中止会沿函数调用向上传播：

```text
fun divide_or_abort(a: u64, b: u64, trap: Trap) -> u64 {
  trap.assert(b != 0);
  a / b
}

fun main(trap: Trap) -> u64 {
  wrapping_add(10, divide_or_abort(2, 0, trap))
}
```

运行结果：

```text
Trap.contractViolation
```
