# Fun

Fun 是一门使用 Lean 4 实现、面向高可靠软件的编程语言。项目包含编译器、参考解释器以及针对运行时求值语义的形式化证明。

## 环境要求

- **构建与运行**：Lean 4（4.35 及以上）与 Lake
- **完整检查与测试**：`lit`、`FileCheck`、`not`（LLVM 工具链）、`editorconfig-checker`

## 常用命令

| 命令 | 作用 |
| --- | --- |
| `make all` | 依次执行静态检查、构建与全部测试 |
| `make build` | 构建库与命令行工具 `fun` |
| `make check` | 执行零警告构建、导入检查、证明检查与格式检查 |
| `make test` | 运行单元测试与文件测试 |
| `make clean` | 清理构建与测试产物 |

## 命令行工具

```sh
fun <file.fun>                       # 编译并运行程序
fun --dump-ast <file.fun>            # 打印解析后的语法树
fun --dump-ir <file.fun>             # 打印检查后的中间表示
fun --verify-diagnostics <file.fun>  # 校验源码中的期望错误注释
```

## 目录结构

```text
.
├── src/
│   └── Fun/
│       ├── Common/       # 源码位置与分阶段错误定义
│       ├── Syntax/       # 词法、语法分析与表层语法树
│       ├── Core/         # Core TT 语法、NbE 与独立内核类型检查
│       ├── Elab/         # 前端双向精化、内置定义与诊断格式化
│       ├── Lower/        # 重数与零大小能力擦除降级
│       ├── Runtime/      # 运行时中间表示与参考解释器
│       └── Pipeline.lean # 编译与执行流水线入口
├── proof/
│   └── Proof/
│       ├── Core/         # Core TT 语法、NbE 与静态类型健全性证明
│       ├── Lower/        # 擦除语义等价与纯程序无 Trap 证明
│       └── Runtime/      # 小步操作语义与求值等价证明
├── tools/                # 命令行工具与诊断校验器
├── test/
│   ├── Unit/             # 单元测试
│   └── Lit/              # 文件测试（Syntax / Elab / E2E）
├── scripts/              # Makefile 流程、公理检查与测试配置
└── docs/                 # 语言文档与设计说明
```

## 文档

- [语言参考](docs/reference.md)：当前支持的语法、静态规则、求值规则与命令行用法
- [架构说明](docs/architecture.md)：当前目录分区、编译流水线、关键实现机制与构建测试组织
- [语言设计与风险分析](docs/language-design.md)：目标设计、主要取舍、风险边界与研究优先级
- [契约系统设计](docs/design/contracts.md)：`where` 契约、精化类型与标准库 `assert` 设计
- [能力系统设计](docs/design/capabilities.md)：`cap` 能力边界与 `using` 上下文传递设计

## 许可证

本项目采用 [MIT License](LICENSE)。
