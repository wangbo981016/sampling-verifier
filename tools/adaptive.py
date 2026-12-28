"""Exact-rational reference for certified CDF decisions and RNG budgets.

The caller supplies *proved*, outward enclosures. This module does not infer
the error of a device reduction. RNG model: independent fair bits, [0, 1).
"""
from fractions import Fraction as F


def law(weights):
    w = [F(x) for x in weights]
    if not w or min(w) < 0 or sum(w) <= 0:
        raise ValueError("finite nonnegative weights with positive total required")
    return [x / sum(w) for x in w]


def safe_hit(center, error, weight, reverse=False):
    center, error, weight = map(F, (center, error, weight))
    if error < 0 or weight <= 0:
        raise ValueError("nonnegative radius and positive weight required")
    lo, hi = center - error, center + error
    return (0 < lo and hi <= weight) if reverse else (0 <= lo and hi < weight)


def update_error(previous, mass_error, operation_error):
    errors = list(map(F, (previous, mass_error, operation_error)))
    if min(errors) < 0:
        raise ValueError("negative error radius")
    return sum(errors)


def ceil(x):
    x = F(x)
    return -(-x.numerator // x.denominator)


def grid_report(weights, bits, grid="full"):
    """Exact inverse CDF counts; no enumeration of the 2**bits states."""
    p = law(weights)
    if type(bits) is not int or bits < 0:
        raise ValueError("bits must be a nonnegative integer")
    if grid not in ("full", "open") or (grid == "open" and bits == 0):
        raise ValueError("grid must be full or open, with a nonempty state space")
    m, prefix, last = 1 << bits, F(0), 0
    states = m if grid == "full" else m-1
    counts = []
    for x in p:
        prefix += x
        cut = ceil(m * prefix)
        if grid == "open":
            cut = max(0, cut-1)
        counts.append(cut - last)
        last = cut
    q = [F(n, states) for n in counts]
    return {
        "counts": counts,
        "probabilities": q,
        "tv": sum(abs(a-b) for a, b in zip(p, q)) / 2,
        "relative": [abs(a-b)/a if a else F(0) for a, b in zip(p, q)],
    }


def required_bits(min_probability, relative_budget, gap=0):
    """Sufficient bound (2*gap+1)/(2**bits*p_min) <= relative_budget.

    Conditional on ReusableCDF.Close and InRange on the complete grid.
    Support must be checked separately. Not a bound on an arbitrary kernel.
    """
    p, eps = F(min_probability), F(relative_budget)
    if not 0 < p <= 1 or not 0 < eps < 1:
        raise ValueError("positive probability and budget in (0,1) required")
    if type(gap) is not int or gap < 0:
        raise ValueError("nonnegative integer gap required")
    b = 0
    while (1 << b) * p * eps < 2 * gap + 1:
        b += 1
    return b


def lazy_sample(weights, getbit, max_bits=None):
    """Read a prefix of ONE uniform bit stream, refining the same interval.

    Exact CDF reference; almost-sure termination under iid fair bits.
    An optional resource limit raises; it never returns a biased fallback.
    """
    p = law(weights)
    prefix, total = [F(0)], F(0)
    for x in p:
        total += x
        prefix.append(total)
    if p.count(F(1)) == 1:
        return p.index(F(1)), 0
    k, b = 0, 0
    while max_bits is None or b < max_bits:
        bit = getbit()
        if type(bit) is not int or bit not in (0, 1):
            raise ValueError("bit source must return integer 0 or 1")
        k, b = 2*k + bit, b+1
        lo, hi = F(k, 1 << b), F(k+1, 1 << b)
        for i, w in enumerate(p):
            if w and prefix[i] <= lo and hi <= prefix[i+1]:
                return i, b
    raise RuntimeError("unresolved random interval; no fallback permitted")


def adaptive_draw(weights, coin, estimates, radii):
    """Forward residual algorithm with a certified total and mass radii.

    Executable reference: exact weights validate the declared radii and resolve
    ambiguous cases. A device substitutes proved bounds and its exact fallback.
    Returns (token, used_fallback). The coin is fixed, not redrawn.
    """
    weights = [F(x) for x in weights]
    law(weights)  # validate
    coin = F(coin)
    estimates, radii = list(map(F, estimates)), list(map(F, radii))
    if not 0 <= coin < 1 or len(weights) != len(estimates) or len(weights) != len(radii):
        raise ValueError("invalid coin or bound dimensions")
    if any(e < 0 or abs(w-h) > e for w, h, e in zip(weights, estimates, radii)):
        raise ValueError("mass enclosure is unsound")
    remaining = coin * sum(estimates)
    error = coin * sum(radii)
    for i, (w, h, e) in enumerate(zip(weights, estimates, radii)):
        # Certify ownership using the lower bound on the mass. This is the
        # same guard used in CertifiedAdaptive.fast and needs no exact weight.
        if remaining-error >= 0 and remaining+error < h-e:
            return i, False
        if remaining - error >= h + e:
            remaining -= h
            error = update_error(error, e, 0)  # rational reference has no roundoff
            continue
        target, prefix = coin * sum(weights), F(0)
        for j, value in enumerate(weights):
            prefix += value
            if prefix > target:
                return j, True
    raise AssertionError("validated positive law must select a token")
