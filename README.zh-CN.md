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
| 实数语义下的采样定理与硬件无关误差界在哪里？ | [浏览 Mathlib 理论库](theory/Sampling.lean) |
| 编译后的 CuTe DSL 与 Triton GPU PTX 算子如何做白盒验证并链接到数学真值？ | [浏览 Layer-1 PTX 白盒证明](proofs/) |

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

安装 [Lean 和 Lake](https://lean-lang.org/install/)。仓库通过[工具链文件](lean-toolchain)指定 Lean 4.37.0。请在仓库根目录运行命令，每次使用新的输出目录。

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

## Mathlib 理论库

可选的 [Mathlib 子项目](theory/)（Lean 4.37.0，统一入口 [theory/Sampling.lean](theory/Sampling.lean)）提供了硬件无关的采样与投机验证数学真值库：

- **实数语义与基础界**：`Sampling.CDF`、`Sampling.Filters`、`Sampling.Laws`、`Sampling.GumbelRace`、`Sampling.ExpBounds`、`Sampling.Events`——精确逆 CDF、Top-K/Top-P/Min-P/softmax、拒绝采样与 Gumbel-Max 定律、指数区间上下界，以及事件发现的极值定理。
- **量化、选择与端到端 TV 误差预算**：`Sampling.FixedSelection`、`Sampling.TwoLevel`、`Sampling.Quantization`、`Sampling.MinP`、`Sampling.Boundaries`、`Sampling.Bridge`、`Sampling.ErrorBudget`、`Sampling.EndToEnd`、`Sampling.Packing`、`Sampling.Composition`——31 位定点量化总变差界、二进 Min-P 与阈值包络、两级分组/槽位打包，以及跨选择器的端到端 TV 误差组合定理。
- **投机配对、整数界、自适应验证布局与多 CTA Split-V**：`Sampling.Pairing`、`Sampling.Marginal`、`Sampling.IntegerBounds`、`Sampling.VerifyLayout`、`Sampling.SplitV`——整数高度树投机配对与目标边际分布守恒、32/64 位整数溢出与拒绝取模均匀性界、binary32 RNE 存活率单调性、排序键前缀封闭性、压缩 CSR 布局双射，以及确定性多 CTA Split-V 不变量（分块求和无溢出、P 路私有化直方图合并、按组局部和等价、分块在线 softmax、带 50% `ex2.approx` 裕度的 `-22.0` 指数跳过、chunk-max 阈值剪枝、三态并列前缀等价与按行批大小无关性）。

白盒算子验证后端（CUDA/PTX、Triton、Ascend 等）可直接导入 `Sampling` 或具体的 `Sampling.*` 模块，将解码后的算子行为链接到上述分布误差、整数边界与布局不变量。

## Layer-1 PTX 白盒验证套件

[proofs/](proofs/) 目录收录了三套基于 Lean 4.37.0 与 [Lachesis `b8e726c`](https://github.com/builtin-pb/Lachesis/tree/b8e726c91b202bf1ec0018fac19bfa127c65c0a2) 构建的 Layer-1 PTX 白盒形式化证明：

- **[proofs/deepinfer-cute-dsl/](proofs/deepinfer-cute-dsl/README.md)**（73 个 Lean 模块）：直接解码并端到端验证 NVIDIA Blackwell（`sm_103a`）DeepInfer CuTe DSL 单 CTA 融合算子（`sample.rn.ptx` 5,918 条指令、`verify.rn.ptx` 6,853 条指令），覆盖显式舍入卫生边界、CTA 扫描、Philox 拒绝取模与 `(seq, counter)` 流隔离、3-pass radix / Min-P 过滤、有符号 `int64` 高度树投机配对（`twoLevelPair_matches_pairing_paid`）、正权重排除与自适应 FP32 布局验证。
- **[proofs/deepinfer-cute-dsl-splitv/](proofs/deepinfer-cute-dsl-splitv/README.md)**（21 个 Lean 模块）：直接解码并验证全部 12 个 Blackwell（`sm_103a`）DeepInfer CuTe DSL 确定性多 CTA Split-V 算子（`10 sample + 10 verify` 纯 CTA 启动序列，零 `grid.sync`、零 `atom.global`、`CHUNK_V = 16,384`、`S = 10` 分块、2 路 digit-0 共享内存私有化），通过相对路径直接链接 `../../theory`（`Sampling.SplitV`、`Sampling.EndToEnd`、`Sampling.Marginal`），证明全部 20 次启动的 PTX 卫生性与 Lachesis 内存隔离、3 轮直方图 `-22.0f` 跳过仅跳过质量不跳过计数、三态并列前缀等价、`part_q` 控制流后支配性、`int64` `row_offset` 无溢出（`> 2^31`）、普通采样 TV 误差界、投机验证目标边际守恒及 `rl-bitwise` 批大小与行分块无关性。
- **[proofs/deepinfer-triton/](proofs/deepinfer-triton/README.md)**（9 个 Lean 模块，9,875 行）：直接解码并验证全部 11 个 Blackwell（`sm_103a`, `enable_fp_fusion=False`）DeepInfer Triton 算子实例化（`ptx_nofuse/*.ptx`），通过仓库内相对路径 `../../theory` 直接衔接 `Sampling.*` Layer-2 数学真值库，证明全部 11 个算子的 PTX 卫生性（精准隔离仅有的 2 处 `div.full.f32` 为显式假设）、普通采样端到端 TV 误差界与正权排除、投机校验目标边际守恒与双分支正目标权、多轮 Philox 流隔离、负例控制以及具体非空见证。

```sh
# 编译并执行单 CTA CuTe DSL 白盒证明（73 个模块统一 leanchecker -v 重放）
(cd proofs/deepinfer-cute-dsl && lake exe cache get && ./check.sh)

# 编译并执行多 CTA Split-V CuTe DSL 白盒证明（21 个模块 + ../../theory 统一 leanchecker -v 重放）
(cd proofs/deepinfer-cute-dsl-splitv && lake exe cache get && ./check.sh)

# 编译并执行 Triton 白盒证明（9 个模块 + ../../theory 统一 leanchecker -v 重放）
(cd proofs/deepinfer-triton && lake exe cache get && ./check.sh)
```

## 检查项目

```sh
./verify.sh
```

脚本在主机上复查核心 Lean 模块、归档证书和 Python 测试。如果缺少 Z3 或 PyTorch，请查看测试摘要中的跳过项。

如需编译并使用 `leanchecker` 复验 Mathlib 理论库，首次运行前先准备缓存。

```sh
(cd theory && lake exe cache get)
./verify.sh --theory
```
