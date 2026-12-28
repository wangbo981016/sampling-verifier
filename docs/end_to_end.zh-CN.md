# 端到端采样误差上界与形式化证明

[English](end_to_end.md) · [全部误差报告](../examples/end_to_end/report.md)

## 最终要证明什么

目标分布是传入算子的、已经完成过滤的权重经过精确归一化后的分布。输入量化、过滤相对于更早模型分布造成的误差，需要另行计入。

我们分别证明三个目标。

1. 对同一 coin，实际算法与精确整数 CDF 的结果有多大差异，包括错选概率及每个 token 的概率差异。
2. 有限随机数网格相对于连续目标分布引入多大误差。
3. 两部分相加后，每个 token 的绝对误差、相对误差及整体分布误差能控制到多少。

对带可靠误差区间和精确回退的自适应算法，可以证明每个合法 coin 都与精确 CDF 一致，即浮点实现误差为零。随机数离散化误差仍然存在。任意极小概率 token 的统一相对精度保证，在固定随机位数下存在理论障碍。

所有概率不等式都通过精确整数交叉乘法在 Lean 中表达。分母正值条件在解释概率时必须成立。新增证明没有使用未完成证明或新公理。依赖检查显示的基础逻辑依赖为 propext、Classical.choice、Quot.sound。

## 统一定义

保留的正概率 token 按既定顺序排列，共 K 个。令

$$
D=\sum_{i=0}^{K-1}w_i>0,\qquad
W_j=\sum_{i<j}w_i,\qquad
P_i=\frac{w_i}{D},\qquad F_j=\frac{W_j}{D}.
$$

有理权重可以同时乘以公共分母，转为精确整数。FP32、BF16 输入的既定有限值本身就是二进制有理数，因此可以精确解码。类型的有效位数不代表累加过程中小数项不会丢失。

零概率 token 必须满足实际输出概率为零。分析时将正概率 token 映射为连续的 rank，保留其原始顺序。EndToEnd.compress_close 证明删除零质量区间后的 gap 契约转换，relabel_hits 和 relabel_disagreements 证明重新映射 token ID 不改变计数和错选率。若未完成这一步，可直接使用词表大小，得到更宽松的界。

设 $M=2^b$，整数 CDF 的边界为

$$
c_j=\left\lceil \frac{MW_j}{D}\right\rceil.
$$

完整均匀网格为 $u=k/M,\ 0\le k<M$。精确 CDF 返回满足

$$
c_i\le k<c_{i+1}
$$

的 token。上边界是严格不等式，正好等于边界时归入下一个正概率 token。

设 $h(k)$ 为精确返回结果，$f(k)$ 为实际返回结果，定义

$$
G_i=\Pr[h(k)=i],\qquad Q_i=\Pr[f(k)=i].
$$

比较两算法时使用同一个 coin。对一个已经指定数值的 coin，是否错选是确定事件。本文“同 coin 错选率”是对全部等概率 coin 计数后的比例。

输出 i 对应的 gap 定义为

$$
\operatorname{gap}(k,i)=
\max\{(c_i-k)_+,\ (k+1-c_{i+1})_+\}.
$$

全部 coin 的 gap 不超过 e 等价于

$$
c_{f(k)}\le k+e,\qquad k<c_{f(k)+1}+e.
$$

这就是 ReusableCDF.Close 的内容。合法输出范围和零概率保护需要同时成立。

逐 token 有精确的带符号分解

$$
Q_i-P_i=(Q_i-G_i)+(G_i-P_i).
$$

前一项是实现误差，后一项是随机数离散化误差。取绝对值后使用三角不等式，不需要假设两项独立。

## 完整均匀网格的推导

### 同 coin 错选率

如果 $f(k)\ne h(k)$，两者之间必有内部边界 $1\le j<K$。

- 若 $f(k)<j\le h(k)$，精确结果说明 $k\ge c_j$，gap 契约说明 $k<c_j+e$。
- 若 $h(k)<j\le f(k)$，得到 $c_j-e\le k<c_j$。

所以每个错选点都落在某个整数区间

$$
[c_j-e,c_j+e)\cap\{0,\ldots,M-1\}
$$

内。每个区间最多包含 $2e$ 个网格点，共 $K-1$ 个内部边界。并集上界给出

$$
\Pr[f(k)\ne h(k)]
\le \min\left(1,\frac{2e(K-1)}{M}\right).
$$

这个证明不要求实际采样函数单调。Lean 的 mismatch_bound 直接证明错选指示函数被各边界的跨越指示函数之和控制。

### 单 token 实现误差

定义 $H_j=\#\{k:f(k)<j\}$。在边界附近宽度为 $2e$ 的区域之外，输出落在边界哪一侧已经确定，因此

$$
c_j-e\le H_j\le c_j+e
$$

并按合法网格范围截断。精确 CDF 的对应前缀计数是 $c_j$。单 token 计数是相邻两个前缀计数之差，所以

$$
|Q_i-G_i|\le\frac{2e}{M}.
$$

此处仍然不要求 f 单调，也没有把整体错选率误当成单 token 的精确误差。

### 随机数离散化误差

令 $r_j=c_j-MF_j$。由向上取整定义，$0\le r_j<1$。于是

$$
G_i-P_i=\frac{r_{i+1}-r_i}{M},
\qquad |G_i-P_i|<\frac1M.
$$

由三角不等式得到

$$
|Q_i-P_i|\le\frac{2e+1}{M},
\qquad
\left|\frac{Q_i}{P_i}-1\right|
\le\frac{2e+1}{MP_i}\quad(P_i>0).
$$

若全部保留 token 都满足 $P_i\ge p_{\min}>0$，统一相对误差界就是
$(2e+1)/(Mp_{\min})$。这说明绝对误差很小，也可能对极小概率 token 构成很大的相对误差。

### TV 与错选率的关系

定义 $\operatorname{TV}(A,B)=\frac12\sum_i|A_i-B_i|$。逐项求和并使用 TV 不超过 1，得到

$$
\begin{aligned}
\operatorname{TV}(P,G)&\le\min(1,K/(2M)),\\
\operatorname{TV}(G,Q)&\le\min(1,Ke/M,2e(K-1)/M),\\
\operatorname{TV}(P,Q)&\le\min(1,K(2e+1)/(2M)).
\end{aligned}
$$

同时，coupling 定理独立证明

$$
\operatorname{TV}(G,Q)\le\Pr[f(k)\ne h(k)].
$$

对一个错选 coin，两个输出指示向量的 L1 距离恰为 2。对全部 coin 求和，就得到上述关系。单独知道 TV，只能给错选率提供下界，不能得到所需的错选率上界。例如两个等概率 token 的结果全部互换，TV 为 0，同 coin 错选率为 1。

## 仓库实际使用的开区间网格

GridCover.lean 中的 Schedule.all_coins 覆盖 $1\le k<2^{24}$，即开区间 $(0,1)$ 中的 $N=M-1$ 个状态。完整网格本来就不含 1，开区间网格额外排除了 0。各状态等概率仍是实际 RNG 需要满足的条件。

对应的精确前缀计数为

$$
d_j=(c_j-1)_+.
$$

令 $k=\ell+1$，便转为 N 个状态的网格。gap 契约保持 e 不变，所以

$$
\Pr[f\ne h]\le\min(1,2e(K-1)/N),
\qquad |Q_i-G_i|\le2e/N.
$$

随机数离散化误差不能直接替换分母。精确前缀误差满足

$$
-\frac1M\le\frac{d_j}{N}-F_j<\frac1M.
$$

当 $c_j=0$ 时有 $F_j=0$。当 $c_j>0$ 时，将
$MF_j\le c_j<MF_j+1$、$c_j\le M$ 及 $d_j=c_j-1$ 代入，分别得到两个方向的界。相邻前缀误差相减后得到

$$
|G_i-P_i|<\frac2M.
$$

一般不能声称 $|G_i-P_i|<1/(M-1)$。反例是 $M=4$，
$P=(0.25,0.51,0.24)$。三个合法 coin 为 0.25、0.5、0.75，
全部选中间 token，其误差为 $1-0.51=0.49>1/3$。

对区间 $[1/M,(M-1)/M+\delta)$，令 $\delta$ 从正侧趋近零，误差趋近 $2/M$，所以这个严格界不可统一缩小。

令 $B=2e/N+2/M$，有

$$
\begin{aligned}
|Q_i-P_i|&<B,& |Q_i/P_i-1|&\le B/P_i,\\
\operatorname{TV}(P,G)&\le\min(1,K/M),&
\operatorname{TV}(G,Q)&\le\min(1,Ke/N,2e(K-1)/N),\\
\operatorname{TV}(P,Q)&\le\min(1,Ke/N+K/M).
\end{aligned}
$$

Lean 的 open_token_total 证明交叉相乘后的整数不等式

$$
M\,|Dq_i-Nw_i|<MD(2e)+2ND.
$$

这里 $q_i$ 是实际输出计数，概率分母为 DN。open_l1_total 证明求和后的 TV 界和不超过 1 的截断。

FP32 返回类型本身不能推出 24 bit 均匀随机网格。类型只限制可表示数值，无法决定随机源的状态数、到浮点数的转换重数、端点、均匀性及跨次调用的独立性。单次分布界依赖对应的边缘均匀分布，序列级保证还需要讨论独立性。

Schedule.Plan.bits 表示输入权重的整数缩放精度，仍沿用原有的 24 到 40 范围，与本文的 RNG 位数 b 不同。通用定理和报告支持任意 b，不表示仓库现有 24 bit RNG 模型已被改成其他位数。

## 从业务预算反推随机位数

设相对误差预算为 $0<\epsilon<1$，TV 预算为 $\tau>0$，错选率预算为 $\eta>0$。在候选精度下 e 已被认证时，完整网格的充分条件为

$$
\begin{aligned}
b&\ge\max(0,\lceil\log_2((2e+1)/(\epsilon p_{\min}))\rceil),\\
b&\ge\max(0,\lceil\log_2(K(2e+1)/(2\tau))\rceil),\\
b&\ge\max(0,\lceil\log_2(2e(K-1)/\eta)\rceil).
\end{aligned}
$$

分子为零的错选率条件直接返回 0 bit，不计算零的对数。开区间网格至少需要 1 bit。

ErrorBudget.requiredBits 用整数除法和 log2 计算，并证明

$$
\operatorname{requiredBits}(a,d)\le b
\iff a\le d\,2^b\quad(d>0).
$$

relative_bits_sufficient、tv_bits_sufficient、mismatch_bits_sufficient 将这个等价式与实际概率界连接。uniform_relative_budget 使用 $D p_n\le w_i p_d$ 表达 $P_i\ge p_n/p_d$，全部使用整数交叉乘法。

开区间网格应检查

$$
2e/(M-1)+2/M\le\epsilon p_{\min},\quad
Ke/(M-1)+K/M\le\tau,\quad
2e(K-1)/(M-1)\le\eta.
$$

可执行报告逐个寻找满足这些界的最小 b。更保守的显式充分条件为

$$
M\ge1+\frac{2e+2}{\epsilon p_{\min}},\quad
M\ge1+\frac{K(e+1)}{\tau},\quad
M\ge1+\frac{2e(K-1)}{\eta}.
$$

对右侧取以 2 为底的向上对数即可。shifted_bits_iff 证明对应 $M-1$ 分母的整数等价式。当 TV 或错选预算至少为 1 时，截断可能使该预算自动满足。

### e 可能随 b 增长

若实际归一化边界的物理误差为 $|\widehat F_j-F_j|\le\delta$，且算法确实按这些边界的向上取整结果完成穿越，则

$$
e\le\lceil M\delta\rceil.
$$

ErrorBudget.physical_to_grid 证明向上取整的 Lipschitz 界，physical_scan 再将它与实际跨越条件组合。因此完整网格有充分绝对界

$$
|Q_i-P_i|\le 2\delta+\frac3M.
$$

随机位数增加时，固定物理误差不会消失，相对误差中也保留 $2\delta/P_i$ 项。报告中的最小位数是“e 在目标精度下仍然成立”的条件结果，不能据此宣称任意已有 FP32 实现提高 b 后一定达标。

若原始总质量为 S，误差满足
$|\widehat S-S|\le E_S<S$，某前缀误差为 $E_j$，可使用

$$
\left|\frac{\widehat W_j}{\widehat S}-\frac{W_j}{S}\right|
\le\frac{E_j+E_S}{S-E_S}.
$$

推导来自通分后展开分子，并使用 $0\le W_j\le S$。若商也经浮点舍入，还要加入商运算的误差。剩余阈值算法还必须累计初始阈值、历次质量和减法误差。仅分析某个边界的累加误差并不能自动覆盖任意 fallback。

## 自适应高精度 CDF 的完整证明链

新增 CertifiedAdaptive.sample 是可以执行的 Lean 算法，fast 路径只读取估计值和误差区间，精确权重仅用于回退。

1. **归约误差**
   每个叶子携带精确质量、计算中心和输入或转换误差。若节点加法满足
   $|\widehat s-(\widehat a+\widehat b)|\le\rho$，则结果误差为
   $E_a+E_b+\rho$。对指定 Reduction 树归纳，reduction_error 证明整个归约误差。
2. **初始阈值误差**
   使用整数尺度 $t=kD$。若总量估计误差为 $E_D$，乘法舍入为 $\rho_t$，
   initial_threshold 证明阈值误差为 $kE_D+\rho_t$。若使用未缩放的 $u=k/M$，对应公式为 $uE_D+\rho_t$。
3. **剩余阈值不变式**
   若 $|r-\widehat r|\le E_r$，跳过质量的误差为 $E_p$，减法舍入界为 $\rho_s$，
   update_radius 证明新的误差半径为 $E_r+E_p+\rho_s$。
4. **安全返回条件**
   必须同时满足 $\widehat r-E_r\ge0$ 和
   $\widehat r+E_r<\widehat p-E_p$，才能保证精确残差落在该 token 的半开区间中。
   安全跳过条件为 $\widehat p+E_p\le\widehat r-E_r$。
5. **精确回退**
   不能认证返回或跳过时，用原始 coin 和原始权重执行精确整数 CDF。
   exact_sound 对任意非负权重、正总量证明精确区间归属。不会重抽 coin，也不会猜测末尾 token。
6. **所有 coin 的 gap**
   sample_sound_on 对 fast 和 fallback 的组合做归纳证明。
   ownership_to_gap 将区间归属转成整数 CDF 条件。
   draw_correct_on 因而得到全部合法 coin 的 gap 为零，无需预先假设该结论。
7. **分布误差**
   reduction_draw_correct_on 将归约和乘法契约接入上述证明。
   reduction_end_to_end 证明同 coin 错选率为零，并保留有限 RNG 导致的误差界。
   开区间结果通过限制合法 coin 集合得到。

SubBoundOn 只对当前行可能经过的有限组减法操作数提出误差要求。为精确减法等情况，还提供采用全局 SubBound 的便捷定理。设备证明应按实际取值范围提供误差界，无需声称所有无界整数上 FP32 都有统一有限误差。

这是所给自适应算法的条件正确性证明。仍需由设备实现补充以下证据。

- 确切的归约树、舍入模式、转换过程及各运算的向外误差界。
- 输入的精确解码、非正规数处理、溢出约束和比较语义。
- 区间构造与实际运行代码的一致性。
- 精确回退的实现及其端点语义。
- 真实 RNG 到 coin 的映射和概率分布。

scaled 前提明确规定精确表示关系
$\operatorname{massPrefix}(i)=MW_i$。这是一项数据编码等式。

FP64、双 FP32 或其他格式都可以作为中心值的表示。固定格式本身不能证明区间可靠，也不能自动实现精确回退。双 FP32 的误差需要包含各项乘加误差。精确命中边界时，可能需要整数比较才能可靠终止。

ScheduleBounds.certified_contract 将已有 Schedule.all_coins 的有限行证书连接到合法输出、零概率保护和 OpenClose。certified_distribution 再连接到开区间端到端分布界。其 cut 对应关系和 Limits.Ideal 是显式前提。进一步的 normalized_certificate_distribution 从已归一化的具体行构造精确网格和参考函数，因此不再外加 gap 或理想 CDF 对应关系假设。未压缩行使用词表长度，证明零质量区间压缩后才能换成 K。

## 有限随机精度的不可避免限制

一次 b bit 均匀随机数共有 M 个状态。任何确定性采样算法的每个输出概率都是 $n_i/M$，其中 $n_i$ 为整数。因此

$$
Q_i>0\Longrightarrow Q_i\ge1/M.
$$

若 $0<P_i<1/((1+\epsilon)M)$，只要该 token 能被采到，就有
$Q_i>(1+\epsilon)P_i$，违反相对误差上界。如果完全不采它，相对误差为 1，又大于 $\epsilon<1$。

tiny_relative_impossible 分别证明这两种情况，并给出无法同时满足上下相对误差条件的结论。开区间均匀源将 M 替换为 $M-1$，最小非零概率更大。

例如 $P=(1/2,2^{-40},1/2-2^{-40})$，完整 24 bit 网格的精确 CDF 使中间 token 获得一个状态。它的实际概率是 $2^{-24}$，相对误差为 65535。浮点运算完全精确、gap 为零，也不会改变这个结果。

使用可变长度独立公平随机比特流，可以摆脱固定状态数限制，但需要另行证明随机性和终止性质。

## 可执行报告与复现

报告枚举完整网格、开区间网格各 400 组，共 800 组。

- b 取 24、32、48、53。
- K 取 32、128、1024、8192、131072。
- e 取 0、1、2、64。
- $p_{\min}$ 取 $10^{-3},10^{-5},10^{-7},10^{-9},10^{-12}$。

CSV、JSON 保存精确分数。Markdown 表格使用科学计数法展示。报告包含同 coin 错选率、单 token RNG 和实现误差、三个 TV 界、最大相对误差、最小充分位数及业务预算判断。

用户未指定具体业务预算，因此示例选用相对误差 1%、TV 0.001、错选率 0.001。参数可以修改。$Kp_{\min}>1$ 的组合不存在满足条件的分布，报告显式标记不可行，不能判为整体通过。

~~~sh
python3 -m tools.error_budget
python3 -m tools.error_budget --relative 1/100 --tv 1/1000 --mismatch 1/1000
python3 -m tools.error_budget --check
python3 -m tools.audit_proofs --check
lake env lean examples/end_to_end/Witness.lean
bash verify.sh
~~~

回归测试穷举小规模确定性采样函数，包含非单调函数，检查两类网格、边界等号、零概率保护、极小概率限制、物理误差转 gap、自适应扫描及报告可重现性。

有限行证书只覆盖对应输入与执行模型。测试发现的最大 gap、统计抽样及少量边界检查，都不能直接提升为全部硬件输入的端到端证明。
