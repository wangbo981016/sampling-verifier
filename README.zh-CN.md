# Sampling Verifier

[English](README.md) · 简体中文

Sampling Verifier 检查有限精度下的采样结果是否符合目标分布。可以在**写算子之前验证算法设计**，也可以在已有实现上自动搜索反例，或离线复判设备返回的结果。

| 想解决的问题 | 从哪里开始 |
|---|---|
| 归约顺序或回退规则会不会选中禁用词？ | [描述计算步骤，覆盖一行输入的全部随机点](docs/schedule.zh-CN.md) |
| 能否让求解器找出超预算的分布？ | [搜索两级逆 CDF 模型](docs/model.zh-CN.md) |
| 精度转换或阈值舍入会不会改变结果？ | [探索 Top-K、Top-P、Min-P、Gumbel-Max 与拒绝采样](docs/selection.zh-CN.md) |
| 怎样接入现有算子，开启或关闭求解器引导？ | [运行验证与接入适配器](docs/workflow.zh-CN.md) |
| 每次都返回合法 token，频率或相邻位置的重复率仍可能异常吗？ | [用固定分布检查三个位置](docs/streams.zh-CN.md) |
| 不预先指定检查哪个 token 或结果组合，能自动发现吗？ | [学习事件，冻结后用独立样本复核](docs/events.zh-CN.md) |
| 如何解释和复现失败？ | [判定结果、误差预算和历史数据回放](docs/validation.zh-CN.md) |

## 端到端浮点与随机数误差

[数学推导和 Lean 证明](docs/end_to_end.zh-CN.md) 分别处理浮点实现误差、随机数离散化误差、同 coin 错选率、相对误差及实际开区间网格，并给出自适应 CDF 的证明链。
[800 组精确误差报告](examples/end_to_end/report.md) 覆盖两种网格。
运行 `python3 -m tools.error_budget --check` 可以检查报告是否可重现。

## 黑盒验证如何自动发现偏差

```mermaid
flowchart TB
    spec["人工定义采样规格<br/>和合法输入域"] --> inputs["自动生成测试输入"]
    inputs --> reference["计算数学参考分布"]
    inputs --> kernel["运行真实 Kernel<br/>采集发现阶段样本"]
    reference --> learn["Lean 自动选出<br/>偏差最大的事件"]
    kernel --> learn
    learn --> freeze["冻结选中的事件"]
    freeze --> confirm["用独立随机样本再次验证"]
    confirm --> result["统计判定与 Lean 证书"]

    classDef focal fill:#dbeafe,stroke:#2563eb,color:#172554,stroke-width:2px
    class learn focal
```

第一批样本用来发现值得检验的事件。例如，Lean 可以选出一组出现频率高于独立抽样预期的 token 对。先冻结这组 token 对，再对相同输入分布独立采样。[事件验证指南](docs/events.zh-CN.md)介绍了 `learn`、`check`、`verify` 的用法和证书的证明范围。

## 从五个 token 开始

安装 [Lean 和 Lake](https://lean-lang.org/install/)。仓库通过[工具链文件](lean-toolchain)指定 Lean 4.35.0。请在仓库根目录运行命令，每次使用新的输出目录。

```sh
lake build
lake exe samplecheck cover examples/grid/plan.json examples/grid/weights.json out/covered
lake env lean out/covered/Witness.lean
```

[输入行](examples/grid/weights.json)的权重为 `[33554428, 1, 1, 2, 0] / 2²⁵`。随机点为整数 `k` 除以 2²⁴，两端都不取。对这行输入和[指定计算计划](examples/grid/plan.json)，Lean 证明**全部 16,777,215 个合法随机点**都选中正权重项，且到所选项参考区间的距离不超过一格。

现在只改变一处规则。当块总量越过目标、块内却没有任何前缀越过目标时，返回词表末项。

```sh
lake exe samplecheck cover examples/grid/row-end.json examples/grid/weights.json out/failed
```

预期**退出码为 2**，判定为 `NO_SUPPORT`。在 `k = 16777215` 时模型返回了权重为零的 token 4，正确结果是 3。放宽格点预算也不能允许零概率输出。两次运行均保存 Lean 证书，证明范围限定在给出的模型与输入。

## 验证已有实现

省略 `budget` 后，验证器自动寻找观测中的大偏差，并用候选浮点模型解释各项最大偏差。零概率和非法输出仍然报错。显式设置零预算会要求精确比较。详见[无预算观测](docs/validation.zh-CN.md#无预算观测)。

[CPU 示例](plans/cpu.json)除了 Lean 和 Lake，还需要 Python 3.11+、PyTorch，以及 `PATH` 中的 `z3`。开发环境使用 Z3 5.5.0。

```sh
python3 -m tools.audit run plans/cpu.json out/cpu
```

查看 `out/cpu/report.md`。示例特意探测数值边界，可能返回退出码 2。[判定指南](docs/validation.zh-CN.md)介绍如何区分硬约束失败、数值超预算和未决结果。

即使上一步发现了问题，也可以用以下命令从记录的数值重新生成判定和证书。

```sh
python3 -m tools.audit verify out/cpu
```

复验成功表示存档与重算结果一致，报告仍会保留原始失败。

真机验证可参考 [CUDA](plans/cuda.json) 和 [Ascend](plans/ascend.json) 配置。[工作流指南](docs/workflow.zh-CN.md)介绍自定义适配器、远程执行，以及不用求解器提示、只根据设备反馈继续探索的[盲测](plans/blind.json)。设备证书核验给定的输入和输出。编译后内核与数学模型是否等价，需要另行证明。

## 检查项目

```sh
./verify.sh
```

脚本在主机上复查核心 Lean 模块、归档证书和 Python 测试。如果缺少 Z3 或 PyTorch，请查看测试摘要中的跳过项。

可选的 [Mathlib 子项目](theory/)包含实数语义下的采样定理，以及 logits 验证所用指数上下界的证明。首次运行前先准备缓存。

```sh
(cd theory && lake exe cache get)
./verify.sh --theory
```

### 自适应 CDF 与随机数误差

[误差界与随机位预算](docs/adaptive.md)补充了残余阈值的区间证明、逐 token
相对误差的充分条件，以及按需追加随机位的精确有理数参考实现。
其中硬件归约误差界仍是调用方需要证明的前提，不代表已认证任一设备算子。
