"""Run with python3 examples/end_to_end/demo.py. No accelerator is required."""
import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tools.adaptive import adaptive_draw, grid_report
from tools.error_budget import bounds, required_bits


def main():
    weights = [F(1, 2), F(1, 2**40), F(1, 2)-F(1, 2**40)]
    for grid in ("full", "open"):
        report = grid_report(weights, 24, grid)
        print(grid, "tiny-token count", report["counts"][1],
              "relative error", report["relative"][1])
    # The endpoint correction is observable even with exact arithmetic.
    report = grid_report([25, 51, 24], 2, "open")
    assert report["counts"] == [0, 3, 0]
    print("open-grid counterexample", report["probabilities"], "TV", report["tv"])

    for coin in (F(1, 8), F(1, 2)):
        token, fallback = adaptive_draw([1, 1], coin, [F(9, 8), F(7, 8)],
                                        [F(1, 8), F(1, 8)])
        print("adaptive", "coin", coin, "token", token, "fallback", fallback)

    for grid in ("full", "open"):
        row = bounds(53, 8192, 1, F("1e-12"), grid)
        print(grid, "53-bit worst-case relative bound", row["relative"])
        print(grid, "required bits under fixed certified gap",
              required_bits(8192, 1, F("1e-12"), F("0.01"),
                            F("0.001"), F("0.001"), grid))


if __name__ == "__main__":
    main()
