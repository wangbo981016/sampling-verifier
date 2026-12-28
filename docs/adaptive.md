# Adaptive CDF and finite random-bit budgets

See the [end-to-end proof guide](end_to_end.md) for the complete algorithm proof,
open-grid corrections, mismatch bounds and executable error reports.

## Scope and objective

AdaptiveCDF.lean proves conditional interval safety and composes the existing
Limits.one_token theorem with a relative budget. tools/adaptive.py is an exact
rational reference. No theorem here identifies an actual
device reduction with this model or proves its IEEE rounding bound.

The target is P_i = w_i / sum(w) for finite nonnegative supplied weights.
Input quantization and filtering require separate analysis. The objective is
Q_i=0 for zero weights and |Q_i/P_i-1| <= epsilon for every positive weight.
Small total-variation error does not alone guarantee accuracy for rare tokens.

## Adaptive arithmetic

Carry a certified enclosure [lo,hi] for the exact residual. After subtracting
a mass interval [a,b], the residual belongs to [lo-b,hi-a].
subtract_sound proves this rule. Symmetric radii propagate as
E_next = E_previous + E_mass + E_operation (update_radius).

Forward ownership requires 0 <= lo and hi < weight. Reverse ownership requires
0 < lo and hi <= weight. forward_hit, reverse_hit and the two skip theorems
prove these implications. An inconclusive enclosure must request refinement.

For a nonnegative sum with verified tree depth d, nearest rounding, d*u < 1, and no
underflow or overflow, standard analysis gives gamma_d=d*u/(1-d*u).
The absolute error is at most gamma_d*exact_sum, or
gamma_d/(1-gamma_d)*computed_sum when gamma_d < 1. This analytic estimate is a prerequisite,
not a formalized floating-point theorem in this contribution. Real hardware
needs its reduction tree, casts, subnormals and compiler transformations checked.
Bounds must be rounded outward. Compensated subtraction needs its own local
error proof and cannot recover bits already lost during mass reduction.
Initial error also includes total-mass computation and coin multiplication.

### A missed near-tie example

In an otherwise zero 8192-element row set
w[0]=1/8, w[1]=2^-27, w[2048]=1/16, w[2049]=1/16-2^-28,
w[2050]=2^-27, w[2051]=1/2, w[2052]=3/16,
w[2053]=1/16-3*2^-28. Exact sum is one.
At coin=1/4, rounding the first block to 1/8 loses 2^-27.
The erroneous residual reaches token 2050 with distance 2^-28 to either end;
the correct token is 2049. A threshold initial_distance*2^-32 is only 2^-34.
Tests compare this heuristic with an enclosure containing the lost mass.
They do not run the external Ascend kernel.

## Finite-grid error and a sufficient bit budget

The declared random source is k/M, 0 <= k < M, uniformly, M=2^b.
For [L,R) the exact count is ceil(M*R)-ceil(M*L). grid_report computes counts
without enumerating M states. The interval [1/2,1/2+2^-40) owns one 24-bit
state: actual probability 2^-24, amplification 65,536. Zero CDF discrepancy
on the same grid does not remove this error. Excluding endpoints, clamping,
integer-to-float conversion and correlations require separate RNG models.

Given Limits.Ideal, InRange and Close on the FULL grid with displacement e,
Limits.one_token gives |Q_i-P_i| <= (2e+1)/M. relative_token derives the
relative budget in integer arithmetic. A sufficient condition is

    2^b * p_min * epsilon >= 2e+1.

required_bits returns the smallest b satisfying this sufficient bound.
For p_min=2^-40 and epsilon=1%, e=0 requires 47 bits (bound 1/128=0.78125%);
e=1 requires 49 bits (bound 3/512=0.5859375%).
Support still needs a separate proof. If changing b changes the implementation
displacement e, re-establish e at that precision.

No fixed b works for arbitrarily small positive probabilities: if
0<P_i<1/((1+epsilon)M), zero hits violates the lower relative bound and
one or more hits violates the upper bound. A restricted input domain may
instead provide a positive p_min.

## Exact reference using additional bits

Interpret an independent fair bit stream as U. After b bits k, U lies in
[k/2^b,(k+1)/2^b). Return only if the entire cell belongs to a token; otherwise
append bits to the SAME prefix. Refine arithmetic independently if necessary.
Never selectively discard an ambiguous prefix and redraw without proof.

lazy_sample implements this reference using exact rational arithmetic.
cell_owned proves the local enclosure implication. Almost-sure termination
follows mathematically because only finitely many boundaries exist and an
independent fair U equals any given boundary with probability zero. This probability-space
argument is documented, not formalized in Lean by this PR.

For K positive tokens, the chance a true random cell needs more bits after b
bits is at most min(1,(K-1)/2^b). K=131072 and b=24 gives less than 0.78125%.
This is not a bound on arithmetic recomputation or measured runtime.
The optional resource cap raises an exception instead of guessing a token.

Independent hierarchical sampling can compose node guarantees only when
every node is certified. Grouping alone cannot ensure this: [1,2^-40] must
eventually separate at a node with a tiny conditional probability.

## Run

    lake build AdaptiveCDF
    python3 -m unittest discover -s tests -p test_adaptive.py

Tests cover forward/reverse endpoints, missed near-tie refinement, grid counts,
relative budgets, exhaustive dyadic sampling, and a 2^-40 event resolved
after 40 bits. No Monte Carlo result is used as a proof.

adaptive_draw is an executable forward-residual algorithm: it checks mass
enclosures, propagates their radii, safely skips or returns, and falls back to
exact rational CDF on ambiguity without changing the coin. It validates
enclosures against the input in this reference implementation; production
hardware must establish them analytically. Tests include both a fast return
and a forced fallback caused by a lost 2^-27 block contribution.
