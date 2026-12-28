"""Exact bounds for two explicitly specified uniform random-number grids.

All decisions use Fraction or integers. Decimal scientific notation is display
only. A supplied gap is a hypothesis to certify anew when RNG precision changes.
Run from the repository root with python3 -m tools.error_budget.
"""
import argparse
import csv
import io
import itertools
import json
from fractions import Fraction as F
from pathlib import Path

BITS = (24, 32, 48, 53)
SUPPORTS = (32, 128, 1024, 8192, 131072)
GAPS = (0, 1, 2, 64)
MIN_PROBS = tuple(map(F, ("1e-3", "1e-5", "1e-7", "1e-9", "1e-12")))


def ceil_fraction(x):
    x = F(x)
    return -(-x.numerator // x.denominator)


def required_bits_ratio(a, d=1):
    """Least b >= 0 with 2**b >= a/d; integer implementation of ceil(log2)."""
    a, d = F(a), F(d)
    if a < 0 or d <= 0:
        raise ValueError("nonnegative numerator and positive denominator required")
    n = ceil_fraction(a/d)
    return 0 if n <= 1 else (n-1).bit_length()


def bounds(bits, support, gap, p_min, grid="full"):
    if type(bits) is not int or bits < (1 if grid == "open" else 0):
        raise ValueError("invalid bit count")
    if type(support) is not int or support < 1 or type(gap) is not int or gap < 0:
        raise ValueError("positive support and nonnegative integer gap required")
    if grid not in ("full", "open"):
        raise ValueError("grid must be full or open")
    p_min = F(p_min)
    if not 0 < p_min <= 1:
        raise ValueError("p_min must lie in (0,1]")
    m = 1 << bits
    n = m if grid == "full" else m-1
    mismatch = min(F(1), F(2*gap*(support-1), n))
    rng = F(1 if grid == "full" else 2, m)
    floating = F(2*gap, n)
    rng_tv = min(F(1), support*rng/2)
    floating_tv = min(F(1), F(support*gap, n), mismatch)
    total = rng+floating
    return {
        "bits": bits, "K": support, "gap": gap, "p_min": p_min,
        "grid": grid, "states": n, "feasible_p_min": support*p_min <= 1,
        "mismatch": mismatch, "rng_abs_strict": rng,
        "floating_abs": floating, "total_abs": min(F(1), total),
        "rng_tv": rng_tv, "floating_tv": floating_tv,
        "total_tv": min(F(1), support*total/2),
        "relative": total/p_min,
    }


def required_bits(support, gap, p_min, relative, tv, mismatch, grid="full"):
    """Sufficient bits for fixed, certified gap. None is not returned on failure.

    For the open grid, monotone integer search checks its actual denominators.
    Passing a constant gap here does not prove the hardware gap is constant.
    """
    p_min, relative, tv, mismatch = map(F, (p_min, relative, tv, mismatch))
    if min(p_min, relative, tv, mismatch) <= 0:
        raise ValueError("budgets and p_min must be positive")
    if grid == "full":
        return {
            "relative": required_bits_ratio(2*gap+1, relative*p_min),
            "tv": required_bits_ratio(support*(2*gap+1), 2*tv),
            "mismatch": required_bits_ratio(2*gap*(support-1), mismatch),
        }
    if grid != "open":
        raise ValueError("unknown grid")
    result = {}
    for name, budget in (("relative", relative), ("total_tv", tv), ("mismatch", mismatch)):
        b = 1
        while bounds(b, support, gap, p_min, grid)[name] > budget:
            b += 1
        result["tv" if name == "total_tv" else name] = b
    return result


def rows(relative=F(1, 100), tv=F(1, 1000), mismatch=F(1, 1000)):
    """800 rows, the complete requested product for each of the two grids."""
    for grid, bits, support, gap, p in itertools.product(
            ("full", "open"), BITS, SUPPORTS, GAPS, MIN_PROBS):
        r = bounds(bits, support, gap, p, grid)
        r.update(relative_budget=relative, tv_budget=tv, mismatch_budget=mismatch)
        r["relative_pass"] = r["relative"] <= relative
        r["tv_pass"] = r["total_tv"] <= tv
        r["mismatch_pass"] = r["mismatch"] <= mismatch
        r["all_pass"] = r["feasible_p_min"] and all(
            r[x] for x in ("relative_pass", "tv_pass", "mismatch_pass"))
        r.update({f"required_bits_{k}": v for k, v in
                  required_bits(support, gap, p, relative, tv, mismatch, grid).items()})
        yield r


def json_value(v):
    return str(v) if isinstance(v, F) else v


def display(v):
    if isinstance(v, F):
        return f"{float(v):.6e}"
    if isinstance(v, bool):
        return "yes" if v else "no"
    return str(v)


def render_reports(data):
    serial = [{k: json_value(v) for k, v in r.items()} for r in data]
    js = "[\n" + ",\n".join("  "+json.dumps(r) for r in serial) + "\n]\n"
    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=list(serial[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(serial)
    columns = ("grid", "bits", "K", "gap", "p_min", "mismatch", "rng_abs_strict",
               "floating_abs", "rng_tv", "floating_tv", "total_tv", "relative",
               "feasible_p_min", "all_pass")
    md = [
        "# End-to-end sampling error report", "",
        "All 800 parameter combinations are included. JSON and CSV store exact fractions.",
        "The decimal values below are for display. RNG per-token bounds are strict.",
        "Illustrative budgets are relative error 1%, TV 0.001 and mismatch 0.001.",
        "A changed budget can be supplied on the command line.",
        "Each gap is a conditional, separately certified maximum at the stated bit count.",
        "Rows with K * p_min > 1 describe impossible support constraints and cannot pass.",
        "Required bit counts in CSV/JSON assume a fixed certified gap for the candidate precision.", "",
        "| " + " | ".join(columns) + " |",
        "| " + " | ".join("---" for _ in columns) + " |",
    ]
    md += ["| " + " | ".join(display(r[c]) for c in columns) + " |" for r in data]
    return {"json": js, "csv": buf.getvalue(), "md": "\n".join(md)+"\n"}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path, default=Path("examples/end_to_end/report"))
    ap.add_argument("--relative", type=F, default=F(1, 100))
    ap.add_argument("--tv", type=F, default=F(1, 1000))
    ap.add_argument("--mismatch", type=F, default=F(1, 1000))
    ap.add_argument("--check", action="store_true", help="verify existing reports without writing")
    args = ap.parse_args()
    reports = render_reports(list(rows(args.relative, args.tv, args.mismatch)))
    for ext, content in reports.items():
        path = args.output.with_suffix("."+ext)
        if args.check:
            if not path.is_file() or path.read_text() != content:
                raise SystemExit(f"stale or absent report {path}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    print(f"{'Verified' if args.check else 'Wrote'} 800 exact-bound rows in three formats")


if __name__ == "__main__":
    main()
