import itertools
import json
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.adaptive import adaptive_draw, ceil, grid_report
from tools.error_budget import bounds, required_bits, required_bits_ratio, rows, render_reports


def exact_law(weights, m, grid):
    total = sum(weights)
    prefix = list(itertools.accumulate(weights, initial=0))
    cuts = [ceil(F(m*w, total)) for w in prefix]
    coins = range(0 if grid == "full" else 1, m)
    output = [next(i for i in range(len(weights)) if k < cuts[i+1]) for k in coins]
    return cuts, list(coins), output


class EndToEndTests(unittest.TestCase):
    def test_all_small_samplers_including_nonmonotone(self):
        cases = 0
        nonmonotone = 0
        for grid, m, weights in itertools.product(
                ("full", "open"), range(2, 7), ((1, 1), (1, 2), (2, 1, 1), (1, 1, 3))):
            cuts, coins, reference = exact_law(weights, m, grid)
            k, n = len(weights), len(coins)
            pc = [F(w, sum(weights)) for w in weights]
            gc = [F(reference.count(i), n) for i in range(k)]
            for g, p in zip(gc, pc):
                self.assertLess(abs(g-p), F(1 if grid == "full" else 2, m))
            for f in itertools.product(range(k), repeat=n):
                gap = max(max(cuts[i]-u, u-cuts[i+1]+1, 0) for i, u in zip(f, coins))
                qc = [F(f.count(i), n) for i in range(k)]
                mismatches = sum(a != b for a, b in zip(f, reference))
                self.assertLessEqual(mismatches, min(n, 2*gap*(k-1)))
                tv_implementation = sum(abs(q-g) for q, g in zip(qc, gc))/2
                self.assertLessEqual(tv_implementation, F(mismatches, n))
                # m is deliberately not restricted to powers of two in this test.
                rng_limit = F(1 if grid == "full" else 2, m)
                per_limit = F(2*gap, n)+rng_limit
                for q, g, p in zip(qc, gc, pc):
                    self.assertLessEqual(abs(q-g), F(2*gap, n))
                    self.assertLess(abs(q-p), per_limit)
                self.assertLessEqual(sum(abs(q-p) for q, p in zip(qc, pc))/2,
                                     min(F(1), k*per_limit/2))
                cases += 1
                nonmonotone += any(a > b for a, b in itertools.pairwise(f))
        self.assertGreater(cases, 1000)
        self.assertGreater(nonmonotone, 1000)

    def test_tv_does_not_upper_bound_mismatch(self):
        exact, swapped = [0, 1], [1, 0]
        tv = sum(abs(F(exact.count(i), 2)-F(swapped.count(i), 2)) for i in range(2))/2
        mismatch = F(sum(a != b for a, b in zip(exact, swapped)), 2)
        self.assertEqual(tv, 0)
        self.assertEqual(mismatch, 1)

    def test_open_endpoint_counterexample(self):
        _, _, f = exact_law([25, 51, 24], 4, "open")
        self.assertEqual(f, [1, 1, 1])
        self.assertEqual(abs(F(f.count(1), 3)-F(51, 100)), F(49, 100))
        self.assertGreater(F(49, 100), F(1, 3))
        self.assertLess(F(49, 100), F(2, 4))

    def test_zero_support_and_ties(self):
        for grid in ("full", "open"):
            _, _, f = exact_law([0, 1, 0, 3, 0], 8, grid)
            self.assertTrue(all(i in (1, 3) for i in f))
        # k=2 is exactly the 1/4 boundary, so belongs to the next positive token.
        self.assertEqual(exact_law([0, 1, 0, 3, 0], 8, "full")[2][2], 3)

    def test_tiny_finite_source_obstruction(self):
        r = grid_report([F(1, 2), F(1, 2**40), F(1, 2)-F(1, 2**40)], 24)
        self.assertEqual(r["counts"][1], 1)
        self.assertEqual(r["relative"][1], 65535)
        for states, en, ed in itertools.product(range(1, 9), (0, 1), (2, 3)):
            p = F(1, (ed+en)*states+1)
            self.assertLess(p, F(ed, (ed+en)*states))
            for hits in range(states+1):
                self.assertGreater(abs(F(hits, states)/p-1), F(en, ed))

    def test_integer_log_budget(self):
        for a, d in itertools.product(range(65), range(1, 20)):
            b = required_bits_ratio(a, d)
            self.assertLessEqual(a, d*(1 << b))
            if b:
                self.assertGreater(a, d*(1 << (b-1)))
        self.assertEqual(required_bits_ratio(0), 0)
        for grid in ("full", "open"):
            b = required_bits(8192, 2, F(1, 10**9), F(1, 100), F(1, 1000),
                              F(1, 1000), grid)
            for name, budget in (("relative", F(1, 100)), ("tv", F(1, 1000)),
                                 ("mismatch", F(1, 1000))):
                metric = "total_tv" if name == "tv" else name
                self.assertLessEqual(bounds(b[name], 8192, 2, F(1, 10**9), grid)[metric], budget)

    def test_physical_gap_conversion(self):
        for d, m, a, x, y in itertools.product(range(1, 5), range(1, 5),
                                               range(4), range(10), range(10)):
            if abs(x-y) <= m*a:
                self.assertLessEqual(abs(ceil(F(x, d))-ceil(F(y, d))),
                                     ceil(F(m*a, d)))

    def test_certified_scan_exhaustive(self):
        weights = [F(1, 8), 0, F(3, 8), F(1, 2)]
        for radius, signs in itertools.product((F(0), F(1, 128)), itertools.product((-1, 1), repeat=4)):
            estimates = [w+s*radius for w, s in zip(weights, signs)]
            for k in range(64):
                expected = next(i for i, x in enumerate(itertools.accumulate(weights)) if F(k, 64) < x)
                answer, _ = adaptive_draw(weights, F(k, 64), estimates, [radius]*4)
                self.assertEqual(answer, expected)

    def test_proof_dependency_manifest(self):
        root = Path(__file__).resolve().parents[1]
        report = json.loads((root/"examples/end_to_end/proof-dependencies.json").read_text())
        self.assertGreaterEqual(len(report["theorems"]), 80)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        for deps in report["theorems"].values():
            self.assertLessEqual(set(deps), allowed)

    def test_reports_are_complete_exact_and_current(self):
        data = list(rows())
        self.assertEqual(len(data), 800)
        self.assertTrue(any(not r["feasible_p_min"] for r in data))
        self.assertTrue(all(not r["all_pass"] for r in data if not r["feasible_p_min"]))
        root = Path(__file__).resolve().parents[1]/"examples/end_to_end/report"
        for ext, text in render_reports(data).items():
            self.assertEqual(root.with_suffix("."+ext).read_text(), text)


if __name__ == "__main__":
    unittest.main()
