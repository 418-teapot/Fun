# Fun 语言参考

本文档描述 Fun 语言当前支持的语法、静态规则、求值规则与命令行用法。

## 1. 程序结构

一个 Fun 程序由一个或多个顶层函数组成。

最后一个函数必须是入口函数 `main`。`main` 不接受 `comptime` 参数或普通值参数，可声明 `using` 能力参数（类型为 `Trap`），返回类型为 `u64`。

```text
fun add_half(a: u64, b: u64, using trap: Trap) -> u64 {
  wrapping_add(a, checked_div(b, 2))
}

fun main(using trap: Trap) -> u64 {
  let x: u64 = 10;
  let x: u64 = add_half(x, 6);
  wrapping_add(x, 29)
}
```

## 2. 词法

- **空白与注释**：空格、制表符和换行分隔记号。`//` 引导单行注释，持续到行尾。不支持块注释。
- **关键字**：语言保留 8 个关键字——`fun`、`let`、`true`、`false`、`if`、`else`、`comptime`、`using`。其他常见名称（如 `u64`、`bool`、`Type`、`Trap`、`main`、`unfold`、`wrapping_add`、`checked_add`、`checked_div`）都是普通标识符。
- **标识符**：以英文字母或 `_` 开头，后接零或多个英文字母、数字或 `_`。
- **整数字面量**：非负十进制整数，取值范围为 `0` 到 `18446744073709551615`（$2^{64} - 1$）。不支持负号、进制前缀或数字分隔符。
- **符号**：`(` `)` `{` `}` `[` `]` `#` `:` `,` `;` `=` `->` `+` `/` `==` `!=` `<` `<=` `>` `>=` `!` `&&` `||`。未识别字符、未紧跟 `>` 的 `-`、单个 `&` 或单个 `|` 会触发词法错误。

## 3. 语法

```ebnf
Program   ::= Function { Function }
Function  ::= { Attr } "fun" IDENT "(" [ Params ] ")" "->" TypeExpr Block
Attr      ::= "#" "[" AttrItem { "," AttrItem } [ "," ] "]"
AttrItem  ::= IDENT [ "(" [ ArgList ] ")" ]
Params    ::= Param { "," Param } [ "," ]
Param     ::= [ "comptime" | "using" ] IDENT ":" TypeExpr
TypeExpr  ::= Expr

Block     ::= "{" BlockBody "}"
BlockBody ::= "let" IDENT ":" TypeExpr "=" Expr ";" BlockBody
            | Expr

Expr      ::= Or
Or        ::= And { "||" And }
And       ::= Cmp { "&&" Cmp }
Cmp       ::= Sum [ ( "==" | "!=" | "<" | "<=" | ">" | ">=" ) Sum ]
Sum       ::= Div { "+" Div }
Div       ::= Unary { "/" Unary }
Unary     ::= "!" Unary
            | Atom
IfExpr    ::= "if" Expr Block "else" ( IfExpr | Block )
Atom      ::= INT_LIT
            | "true"
            | "false"
            | IfExpr
            | "(" Expr ")"
            | IDENT "(" [ ArgList ] ")"
            | IDENT
ArgList   ::= CallArg { "," CallArg } [ "," ]
CallArg   ::= [ IDENT ":" ] Expr
```

语法规则补充：

- **优先级与结合性**：从低到高依次为 `||`（左结合）、`&&`（左结合）、比较运算 `==`/`!=`/`<`/`<=`/`>`/`>=`（非结合，禁止链式写法如 `1 < 2 < 3`）、`+`（左结合）、`/`（左结合）、一元 `!`（前缀右结合）。圆括号可以改变结合顺序。
- **条件表达式**：`if cond { ... } else { ... }` 是表达式，分支必须用花括号包裹且必须带 `else`；`else` 后可直接接 `if` 组成 `else if` 链。
- **代码块**：代码块包含零或多个以 `;` 结尾的 `let` 绑定，末尾必须跟一个不带分号的表达式作为结果。`let` 绑定不能嵌套在表达式内部。
- **声明属性**：属性写作 `#[...]`，支持多组叠加及组内逗号分隔（空 `#[ ]` 报语法错误）；每组 `#[...]` 之后必须换行（不得与下一组属性或 `fun` 写在同一行）。
- **列表分隔**：参数列表、属性项列表与调用实参列表都支持可选的尾随逗号。

## 4. 静态规则

程序运行前会依次完成以下检查，遇到首个错误即停止并报告位置。

- **参数段顺序**：函数参数必须按 `comptime` -> 普通值参数 -> `using` 顺序排列，且每个函数最多声明 1 个 `using` 参数（类型为 `Trap`）。
- **类型与多态**：内置预置类型包括 `u64`、`bool`（均属于 `Type`）、`Type` 与能力类型 `Trap`。`comptime` 参数类型可为 `Type`、`u64`、`bool` 等纯类型，禁止将 `Trap` 用作 `comptime` 参数类型；普通值参数与辅助函数的返回类型可以是任意属于 `Type` 的纯类型，并可依赖此前声明的 `comptime` 参数（例如 `fun id(comptime T: Type, x: T) -> T`）；`let` 绑定类型可为属于 `Type` 的纯类型或 `Trap`；`using` 参数类型必须为 `Trap`。禁止将 `Trap` 变量用于期望纯值的位置，也禁止在类型或 `comptime` 实参位置使用 `Trap` 变量或调用需要 `Trap` 的函数。
- **条件、比较与逻辑检查**：`if` 条件与 `!`、`&&`、`||` 操作数必须为 `bool`；`if` 两分支类型必须可转换一致且禁止返回 `Trap` 能力类型；`==`、`!=`、`<`、`<=`、`>`、`>=` 接受两个 `u64` 并返回 `bool`。
- **编译期与运行期隔离**：`comptime` 参数仅可在类型注释或调用点的 `comptime` 实参位置使用，禁止出现在运行期表达式中。
- **唯一命名**：顶层函数名不能重复，且不能重定义内置函数 `wrapping_add`、`checked_add`、`checked_div`。同一个函数的参数名不能重复。
- **作用域与遮蔽**：函数内只能访问本函数参数与此前定义的局部变量。内层 `let` 可以与外层变量同名，并遮蔽外层变量；局部绑定也可遮蔽 `Type`、`u64`、`bool`、`Trap` 等预置类型名称。
- **`let` 初始化顺序**：在 `let x: T = v; body` 中，编译器先检查 `v`，再把 `x` 加入 `body` 的作用域。`v` 不能引用正在定义的 `x`。
- **隐式 `using` 解析**：只有当前作用域内的 `using` 参数进入隐式上下文池；`let` 绑定（即使类型为 `Trap`）不进入隐式池。调用需要 `Trap` 的函数（内置 `checked_add`、`checked_div` 的 `using` 形参名均为 `trap`，或带 `using <name>: Trap` 的用户函数）时，若未显式提供 `<name>: <trap>` 命名实参，隐式池中必须恰好存在 1 个匹配的 `Trap` 绑定（0 个或 2 个及以上均报错）。纯函数（如 `wrapping_add`）拒绝接收命名实参。
- **调用与参数对齐**：函数只能调用定义在它之前的顶层函数或内置函数，不支持前向调用与递归。调用点位置实参必须排在命名实参之前，且数量与目标函数的 `comptime` 参数和普通值参数总数一致。
- **属性与展开限制**：当前仅支持无参属性 `#[unfold]`；未知属性、重复属性、为 `#[unfold]` 附加括号参数（含 `#[unfold()]`），或将 `#[unfold]` 用于需要 `Trap` 能力的函数均会静态报错。`#[unfold]` 允许纯函数在编译期规范化与类型转换检查中展开其定义体。
- **入口限制**：`main` 不能出现在非末尾位置，不能声明 `comptime` 参数或普通值参数，且返回类型必须为 `u64`。
- **暂未启用的语法**：中缀 `+`、`/` 目前只能通过语法解析，静态检查会拒绝它们（算术运算需使用 `wrapping_add`、`checked_add`、`checked_div`）。

## 5. 求值规则

程序从 `main` 开始执行，严格按**从左到右**的顺序求值：

1. `let x: T = v; body` 先求值 `v`，将结果绑定到 `x`，再求值 `body`。`Trap` 绑定与 `comptime` 参数在擦除降级至运行时前完全擦除。
2. `wrapping_add(a, b)`、`checked_add(a, b)`、`checked_div(a, b)` 以及比较运算 `a == b`、`a != b`、`a < b`、`a <= b`、`a > b`、`a >= b` 均先求值 `a`，再求值 `b`。
3. `if cond { t } else { e }` 先求值 `cond`，仅求值命中的分支；`a && b` 与 `a || b` 短路求值，左操作数已决定结果时不求值右操作数。
4. `f(a, b)` 从左到右依次求值全部值实参，再进入 `f` 的函数体。

运算与中止规则：

- **`wrapping_add(a, b)`**：执行 64 位无符号加法。超出 `18446744073709551615` 时回绕到 `0`（例如 `wrapping_add(18446744073709551615, 1)` 的结果为 `Value.u64 0`），永不触发中止。
- **`checked_add(a, b)`**：执行 64 位无符号加法。结果超出 `18446744073709551615` 时触发中止 `Trap.overflow`。
- **`checked_div(a, b)`**：执行 64 位无符号整除（向零截断）。除数为 `0` 时触发中止 `Trap.divideByZero`。
- **中止传播**：任意子表达式、实参或被调函数触发 `Trap` 时，程序立刻停止后续求值，并将对应的 `Trap` 作为最终结果返回。

## 6. 命令行工具

可执行文件 `fun` 接受单个 `.fun` 文件路径（路径不能以 `-` 开头）：

| 命令 | 作用 |
| --- | --- |
| `fun <file.fun>` | 编译并运行程序。成功或触发中止时向标准输出打印 `Value.u64 <n>`、`Trap.divideByZero` 或 `Trap.overflow`（退出码 `0`）；出错时向标准错误打印诊断信息（退出码 `1`）。 |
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

除零中止会沿函数调用向上传播：

```text
fun div(a: u64, b: u64, using trap: Trap) -> u64 {
  checked_div(a, b)
}

fun main(using trap: Trap) -> u64 {
  wrapping_add(10, div(2, 0))
}
```

运行结果：

```text
Trap.divideByZero
```
