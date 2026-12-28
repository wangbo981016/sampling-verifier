# End-to-end sampling error

[简体中文](end_to_end.zh-CN.md) · [Adaptive algorithm](adaptive.md) · [Exact reports](../examples/end_to_end/report.md)

## What is guaranteed

The target is the exact normalization of the supplied, already filtered weights.
Input conversion and filtering errors relative to an earlier model distribution
are outside this target. The guarantee separates numerical implementation error
from finite-random-source error, including for very small positive probabilities.

An adaptive sampler with certified outward error bounds and an exact fallback
agrees with exact inverse CDF for every legal coin. This removes implementation
error. Finite RNG precision still prevents a uniform relative guarantee for
arbitrarily small probabilities. Increasing arithmetic precision alone cannot
remove that obstruction.

Theorems are over exact integers. Probability statements below are precisely
their cross-multiplied rational interpretations, with positive denominators.
There are no new axioms or admitted proofs. The Lean foundation dependencies
printed by the modules are `propext`, `Classical.choice` and `Quot.sound`.

## Definitions and endpoint convention

Let the retained positive weights in token order be $w_0,\ldots,w_{K-1}$, with
$D=\sum_i w_i>0$, $W_j=\sum_{i<j}w_i$, $P_i=w_i/D$, and $F_j=W_j/D$.
Rational weights can be scaled by a common positive denominator without
changing any distribution. Finite FP32 and BF16 inputs are exact dyadic
rationals after their bit patterns have been decoded.

Zero-weight token IDs are removed only for the analysis. Their actual output
probability must be zero. The active ranks can be mapped back to the original
IDs without changing probabilities. `compress_close` checks the endpoint
equalities needed for deleting zero-mass intervals, and `relabel_hits` and
`relabel_disagreements` preserve counts under injective relabelling. Using the
vocabulary size instead of K always gives a weaker valid bound.

Put $M=2^b$ and
$$
 c_j=\left\lceil\frac{M W_j}{D}\right\rceil.
$$
On the full grid, a coin is $u=k/M$, $0\le k<M$, uniformly distributed.
Exact inverse CDF returns the unique active rank $i$ with
$$
 c_i\le k<c_{i+1}.
$$
Thus equality at a cumulative boundary belongs to the next positive token.
Let $h(k)$ be this exact result and $f(k)$ the actual result. Define
$$
 G_i=\Pr[h(k)=i],\qquad Q_i=\Pr[f(k)=i].
$$
Both algorithms use the **same coin** when comparing outcomes. For one fixed
numerical coin, mismatch is deterministic. Its probability here is the
fraction of uniformly selected coins for which the two results differ.

The integer gap of an output rank is
$$
 \operatorname{gap}(k,i)=
 \max\{(c_i-k)_+,\ (k+1-c_{i+1})_+\}.
$$
The all-coin hypothesis $\operatorname{gap}(k,f(k))\le e$ is equivalent to
$$
 c_{f(k)}\le k+e,\qquad k<c_{f(k)+1}+e.
$$
This is `ReusableCDF.Close`. It measures displacement in RNG grid steps,
with the strict upper endpoint built in. Valid output and zero-probability
protection are separate obligations.

For each token the signed identity is
$$
 Q_i-P_i=(Q_i-G_i)+(G_i-P_i).
$$
No independence assumption between those two errors is needed.

## Full-grid derivation

### Same-coin mismatch

If $f(k)\ne h(k)$, some internal boundary $j\in\{1,\ldots,K-1\}$
separates their ranks. If $f(k)<j\le h(k)$, exact ownership gives
$k\ge c_j$ while the gap bound gives $k<c_j+e$.
If $h(k)<j\le f(k)$, they give $c_j-e\le k<c_j$.
Every mismatch therefore lies in at least one band
$$
 [c_j-e,c_j+e)\cap\{0,\ldots,M-1\}.
$$
Each band has at most (2e) integer points. A union bound proves
$$
 \Pr[f(k)\ne h(k)]
 \le \min\left(1,\frac{2e(K-1)}{M}\right).
$$
This argument makes no monotonicity assumption about (f).
`mismatch_bound` proves the union bound by summing boundary-crossing indicators.

### Per-token implementation error

Write $H_j=\#\{k:f(k)<j\}$. Outside the same boundary band, the comparison
$f(k)<j$ is forced, so
$$
 c_j-e\le H_j\le c_j+e
$$
with clipping to the legal grid. Exact CDF has $H_j^*=c_j$.
Token counts are differences of adjacent prefix counts. Consequently
$$
 |Q_i-G_i|\le\frac{2e}{M}.
$$
The proof uses prefix counts even when the sampler is non-monotone.
It does not derive a per-token bound by multiplying the mismatch estimate by K.

### RNG quantization and total error

Let $r_j=c_j-MF_j\in[0,1$). Then
$$
 G_i-P_i=\frac{r_{i+1}-r_i}{M},\qquad
 |G_i-P_i|<\frac1M.
$$
Combining both errors gives
$$
 |Q_i-P_i|\le\frac{2e+1}{M},\qquad
 \left|\frac{Q_i}{P_i}-1\right|
 \le\frac{2e+1}{MP_i}\quad(P_i>0).
$$
If all retained $P_i\ge p_{\min}>0$, the last denominator can be
replaced by $Mp_{\min}$. A small absolute error is insufficient to
guarantee a small relative error for a very small token.

### Distribution error and coupling

For distributions (A,B), define
$$
 \operatorname{TV}(A,B)=\tfrac12\sum_i|A_i-B_i|.
$$
Summing the per-token bounds and using TV at most one yields
$$
\begin{aligned}
 \operatorname{TV}(P,G)&\le\min(1,K/(2M)),\\
 \operatorname{TV}(G,Q)&\le\min(1,Ke/M,\,2e(K-1)/M),\\
 \operatorname{TV}(P,Q)&\le\min(1,K(2e+1)/(2M)).
\end{aligned}
$$
The second line also uses the independently proved coupling inequality
$$
 \operatorname{TV}(G,Q)\le\Pr[f(k)\ne h(k)].
$$
A mismatching coin changes the vector of outcome indicators by L1 distance
two, which proves this inequality after summation. It supplies a lower bound
on the mismatch probability if only TV is known. It does not prove the desired
mismatch upper bound. For example, swapping two equally likely outcomes gives
TV zero and mismatch probability one.

## The actual open grid

`Schedule.all_coins` in `GridCover.lean` covers
$1\le k<2^{24}$. This is the open grid ((0,1)), with $N=M-1$
equally likely states. It removes zero from the full grid, which already
excluded one. Uniformity is an additional RNG assumption.

The exact prefix counts become
$$
 d_j=(c_j-1)_+.
$$
Reindexing $k=\ell+1$ makes this a `Grid K (M-1)`. The gap contract
transports to it without changing e. Thus
$$
 \Pr[f\ne h]\le\min(1,2e(K-1)/N),\qquad
 |Q_i-G_i|\le2e/N.
$$
The RNG error requires a different calculation. The exact prefix discrepancy
obeys
$$
 -1/M\le d_j/N-F_j<1/M.
$$
The case $c_j=0$ has $F_j=0$. For $c_j>0$, use
$M F_j\le c_j<M F_j+1$, $c_j\le M$, and
$d_j=c_j-1$ to obtain the two endpoint inequalities. Subtracting adjacent
prefix discrepancies gives the strict token bound
$$
 |G_i-P_i|<2/M.
$$
It is generally false that this is below $1/(M-1)$.
For $M=4$ and $P=(0.25,0.51,0.24)$, all three open-grid coins select
the middle token. Its error is $1-0.51=0.49>1/3$.
Intervals $[1/M,(M-1)/M+\delta)$ approach error $2/M$ as
$\delta\downarrow0$. The strict bound is sharp.

Putting $B=2e/N+2/M$, the open-grid guarantees are
$$
\begin{aligned}
 |Q_i-P_i|&<B,&
 |Q_i/P_i-1|&\le B/P_i,\\
 \operatorname{TV}(P,G)&\le\min(1,K/M),&
 \operatorname{TV}(G,Q)&\le\min(1,Ke/N,2e(K-1)/N),\\
 \operatorname{TV}(P,Q)&\le\min(1,Ke/N+K/M).
\end{aligned}
$$
The stronger strict per-token result does not make every TV inequality strict,
because TV may reach its cap of one.

For example, `open_token_total` proves the integer statement
$$
 M\,|D q_i-Nw_i|<M D(2e)+2ND,
$$
where $q_i$ is the integer count, and probabilities divide by $DN$.
`open_l1_total` sums this result and proves the TV cap.

An FP32 return type does not determine an RNG law. It specifies representable
values, without specifying support, uniformity, conversion multiplicities,
endpoint handling or independence. These results apply only after establishing
the actual mapping from random states to coins. Schedule.Plan.bits controls
the input weight scale and retains its existing range of 24 through 40. It is
different from RNG bits b. The generic theorems and reports allow arbitrary b
without changing the existing 24-bit schedule RNG model. Cross-draw independence is
unnecessary for a single-draw marginal, but matters for sequence guarantees.

## Business budgets and bit counts

Let $0<\epsilon<1$, $\tau>0$ and $\eta>0$ be relative-error, TV and
mismatch budgets. With a **fixed, certified e**, sufficient full-grid conditions
are
$$
\begin{aligned}
 b&\ge\max(0,\lceil\log_2((2e+1)/(\epsilon p_{\min}))\rceil),\\
 b&\ge\max(0,\lceil\log_2(K(2e+1)/(2\tau))\rceil),\\
 b&\ge\max(0,\lceil\log_2(2e(K-1)/\eta)\rceil).
\end{aligned}
$$
When a numerator is zero the corresponding requirement is zero bits, without
taking a logarithm of zero. The full grid permits $b=0$, while the open grid
requires $b\ge1$.

`requiredBits a d` computes $\lceil\log_2(\lceil a/d\rceil)\rceil_+$
using integer arithmetic. `requiredBits_iff` proves exactly
$$
 \operatorname{requiredBits}(a,d)\le b
 \iff a\le d2^b\qquad(d>0).
$$
The relative, TV and mismatch sufficiency theorems apply this result to
integer representations of the budgets and of $p_{\min}$.

For the open grid, check the exact sufficient inequalities
$$
 2e/(M-1)+2/M\le\epsilon p_{\min},\quad
 Ke/(M-1)+K/M\le\tau,\quad
 2e(K-1)/(M-1)\le\eta.
$$
The executable finds the least b satisfying each reported bound. Simpler,
more conservative sufficient bit conditions replace their right-hand
requirements for M by
$$
 M\ge1+\frac{2e+2}{\epsilon p_{\min}},\quad
 M\ge1+\frac{K(e+1)}{\tau},\quad
 M\ge1+\frac{2e(K-1)}{\eta}.
$$
`shifted_bits_iff` proves the integer logarithmic conversion for such
$M-1$ conditions. Caps at one can make requirements vacuous when a TV or
mismatch budget is at least one.

These formulas do not authorize holding e fixed when b changes. If normalized
approximate boundaries satisfy $|\widehat F_j-F_j|\le\delta$, and the
sampler actually crosses their rounded cuts, the ceiling Lipschitz lemma gives
$$
 e\le\lceil M\delta\rceil.
$$
Thus a sufficient full-grid absolute bound is
$$
 |Q_i-P_i|\le2\delta+3/M.
$$
A fixed physical arithmetic error leaves a floor as RNG precision grows.
Relative error correspondingly has a $2\delta/P_i$ term.

For an unnormalized sum S with $|\widehat S-S|\le E_S<S$ and prefix
error $E_j$, a usable boundary enclosure is
$$
 \left|\frac{\widehat W_j}{\widehat S}-\frac{W_j}{S}\right|
 \le\frac{E_j+E_S}{S-E_S}.
$$
This follows by expanding the numerator and using $0\le W_j\le S$.
Include division rounding in addition if the quotient is computed in floating
point. A residual comparison needs its initial target and all intervening
arithmetic errors included as well. `physical_scan` states the precise
rounded-cut and crossing hypotheses, without silently extending this argument
to an arbitrary fallback.

## Adaptive algorithm proof chain

The executable Lean algorithm is `CertifiedAdaptive.sample`.

1. Every input mass has a proved interval around its computed center. Each
   reduction leaf also has an input/cast error interval. At an internal node,
   let $|\widehat s-(\widehat a+\widehat b)|\le\rho$.
   The exact sum lies within radius $E_a+E_b+\rho$ of $\widehat s$.
   Structural induction over `Reduction` proves `reduction_error` for the
   specified tree, without assuming an accumulation order.
2. The target is scaled to exact integer form $t=kD$. If a total estimate
   has error $E_D$, and multiplication has rounding bound $\rho_t$,
   its computed target has error $kE_D+\rho_t$.
   `initial_threshold` proves this bound. When using $u=k/M$ instead,
   the unscaled formula is $uE_D+\rho_t$.
3. At a skip, the invariant is
   $|r-\widehat r|\le E_r$. If the mass has error $E_p$ and rounded
   subtraction has error $\rho_s$, the next residual has error
   $E_r+E_p+\rho_s$. `update_radius` proves the propagation.
4. Fast return is permitted only if
$$
   \widehat r-E_r\ge0,\qquad
   \widehat r+E_r<\widehat p-E_p.
$$
   Safe skip requires $\widehat p+E_p\le\widehat r-E_r$.
   These conditions preserve the strict inverse-CDF endpoint convention.
5. If neither condition holds, the algorithm computes exact integer CDF using
   the **original threshold and original weights**. It neither redraws the
   random coin nor guesses a final token. `exact_sound` proves ownership
   for arbitrary nonnegative weights of positive total.
6. `sample_sound_on` proves fast and fallback ownership. `ownership_to_gap`
   relates exact ownership to the rounded integer cuts. `draw_correct_on`
   therefore derives valid output and gap zero for all coins.
7. `reduction_draw_correct_on` supplies the initial invariant from the
   reduction and multiplication contracts. `reduction_end_to_end` then proves
   mismatch zero and the remaining full-grid RNG/TV bound. The open-grid
   counting theorems apply by restriction to positive coins.

The finite `SubBoundOn` contract checks only operand pairs along the row's
possible scan. It does not require one fixed FP32 error bound over all
unbounded integers. The universal `SubBound` and convenience theorems are
also available for exact subtraction or an abstract uniformly rounded model.

This is a complete conditional proof for the supplied adaptive algorithm.
Outstanding Ascend device obligations are the actual reduction topology and per-operation
outward error bounds, exact input decoding, casts, subnormal/overflow behavior,
comparison semantics, correctly constructed intervals, faithful execution of
the algorithm, exact fallback implementation, and the actual RNG law.
The `scaled` premise states an exact data-representation equality
$\operatorname{massPrefix}(i)=MW_i$.

The algorithm may use FP64, double-FP32, or other centers. A fixed precision
alone does not prove the interval bounds or exact fallback. Two FP32 numbers
are not automatically an exact real number. Adaptive refinement may need
integer arithmetic to resolve exact boundary equalities.

`ScheduleBounds.certified_contract` also connects an existing
`Schedule.all_coins` certificate to the open-grid gap contract, validity and
zero-probability protection. Its distribution theorem requires the displayed
exact-grid correspondence and `Limits.Ideal`. The normalized_certificate_distribution corollary constructs both the grid
and the exact reference from a normalized row, so neither its gap nor its
ideal CDF correspondence is left as an assumption. For an uncompressed row it uses
the vocabulary length. Active-support compression tightens it to K when
`compress_close` and injective relabelling establish the correspondence.

## Finite-source impossibility

For one b-bit uniform source and a deterministic sampler, every output
probability is $n_i/M$ for an integer count $n_i$. Hence
$$
 Q_i>0\implies Q_i\ge1/M.
$$
If $0<P_i<1/((1+\epsilon)M)$, returning that token with positive probability
forces $Q_i>(1+\epsilon)P_i$. Never returning it gives relative error one,
which exceeds $\epsilon<1$. Therefore no such deterministic sampler can
satisfy the relative guarantee.

This remains true with exact arithmetic and gap zero. For a uniform open
grid replace M by $M-1$, making the atom bound slightly stronger.
Variable-length fair bit streams can evade the fixed-source obstruction,
but require their own termination and randomness proof.

With $P=(1/2,2^{-40},1/2-2^{-40})$ on a full 24-bit grid, the middle token
receives one state, $Q_i=2^{-24}$. Relative error is 65535, despite an
exact CDF. The test suite verifies this without enumerating $2^{24}$ states.

## Executable reports and checks

The report contains both grids for all 400 requested parameter combinations,
giving 800 rows. Its JSON and CSV contain exact fractions, the number of
random states, per-token RNG and implementation bounds, mismatch, all three
TV bounds, relative bounds, required bit counts, and business-budget status.

The illustrative defaults are relative error 1%, TV 0.001 and mismatch 0.001.
No business budget was supplied, so these defaults are explicitly configurable.
Combinations with $Kp_{\min}>1$ are infeasible and cannot receive an overall
pass. Conditional bounds remain displayed for inspecting the formulas.

```sh
python3 -m tools.error_budget
python3 -m tools.error_budget --relative 1/100 --tv 1/1000 --mismatch 1/1000
python3 -m tools.error_budget --check
python3 -m tools.audit_proofs --check
lake env lean examples/end_to_end/Witness.lean
bash verify.sh
```

The regression suite exhausts small deterministic samplers, including
non-monotone ones, checks both endpoint conventions, strict boundary ties,
zero weights, physical-to-grid conversion, the finite-source obstruction,
adaptive decisions and deterministic regeneration of all reports.

| Result | Lean location |
|---|---|
| Mismatch upper bound independent of monotonicity | `EndToEnd.mismatch_bound` |
| Coupling bound | `EndToEnd.coupling` |
| Per-token numerical and RNG bounds | `token_implementation`, `token_quantization` |
| Full-grid TV cap | `l1_end_to_end`, `l1_rng`, `l1_implementation` |
| Open-grid endpoint correction and TV | `open_prefix`, `open_token_total`, `open_l1_total` |
| Relative and bit budgets | `ErrorBudget` |
| Source impossibility | `tiny_relative_impossible` |
| Reduction through adaptive correctness | `CertifiedAdaptive` |
| Existing finite-row certificates | `ScheduleBounds` |

A finite-row certificate proves that row and its model. Statistical testing,
a measured maximum gap, or a sampled RNG histogram does not establish an
all-input hardware theorem.
