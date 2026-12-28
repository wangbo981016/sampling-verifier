# Sampling Verifier

English · [简体中文](README.zh-CN.md)

Sampling Verifier checks whether a token sampler respects its probability distribution under finite-precision arithmetic. It can **test a design before you write a kernel**, search for counterexamples in an existing implementation, or replay device observations offline.

| What you want to know | Where to start |
|---|---|
| Can a proposed reduction or fallback select a forbidden token? | [Describe the arithmetic and check every draw for one row](docs/schedule.md) |
| Can a solver find a row that exceeds my error budget? | [Search the two-level inverse CDF model](docs/model.md) |
| Can a cast or a rounded threshold change the result? | [Explore Top-K, Top-P, Min-P, Gumbel-Max and rejection sampling](docs/selection.md) |
| How do I test my kernel with or without solver hints? | [Run an audit and connect an adapter](docs/workflow.md) |
| Can legal draws still have a biased frequency or repeat too often? | [Check a fixed distribution at three positions](docs/streams.md) |
| Can I discover which outcomes to test without choosing an event first? | [Learn an event and freeze it before confirmation](docs/events.md) |
| What does a failure mean, and can I reproduce it? | [Read verdicts, choose budgets and replay recorded data](docs/validation.md) |

## End-to-end numerical and random-source error

The [proof guide](docs/end_to_end.md) separates implementation error from RNG
quantization, proves same-coin mismatch and per-token bounds, handles the actual
open grid, and connects a certified adaptive CDF to the distribution bounds.
The [800-row report](examples/end_to_end/report.md) covers both grid conventions.
Run `python3 -m tools.error_budget --check` to verify report reproducibility.

## How black-box event discovery works

```mermaid
flowchart TB
    spec["Define the sampling law<br/>and valid inputs"] --> inputs["Generate test inputs"]
    inputs --> reference["Compute the reference<br/>distribution"]
    inputs --> kernel["Run the kernel to collect<br/>discovery samples"]
    reference --> learn["Lean selects the event<br/>with the largest gap"]
    kernel --> learn
    learn --> freeze["Freeze the selected event"]
    freeze --> confirm["Test the event on<br/>independent samples"]
    confirm --> result["Statistical decision<br/>and Lean certificate"]

    classDef focal fill:#dbeafe,stroke:#2563eb,color:#172554,stroke-width:2px
    class learn focal
```

The discovery samples determine which outcomes to test. For example, Lean can select a set of token pairs that occur together more often than independence predicts. Freeze that set before collecting fresh draws from the same input distribution. The [event guide](docs/events.md) shows how to run `learn`, `check` and `verify` and explains what the certificate covers.

## Start with five tokens

Install [Lean and Lake](https://lean-lang.org/install/). The [toolchain file](lean-toolchain) pins Lean 4.35.0. Run the following commands at the repository root. Give each run a fresh output directory.

```sh
lake build
lake exe samplecheck cover examples/grid/plan.json examples/grid/weights.json out/covered
lake env lean out/covered/Witness.lean
```

The [input row](examples/grid/weights.json) has weights `[33554428, 1, 1, 2, 0] / 2²⁵`. A draw is an integer `k` divided by 2²⁴, with both endpoints excluded. For this row and [schedule](examples/grid/plan.json), Lean proves that **all 16,777,215 draws** select a positive-weight token within one grid step of its reference interval.

Now change only the fallback used when a tile wins but no local prefix crosses the target.

```sh
lake exe samplecheck cover examples/grid/row-end.json examples/grid/weights.json out/failed
```

Expect **exit code 2** and `NO_SUPPORT`. At `k = 16777215` the model returns token 4, whose weight is zero. The correct token is 3. A grid budget cannot excuse an impossible outcome. Both runs save a Lean certificate. Each certificate applies to the stated model and inputs.

## Audit an implementation

Leave out `budget` to search for large observed errors and compare the most extreme cases with candidate rounding models. Zero probability and invalid outputs still fail. An explicit budget of zero requests exact comparison. See [measurement mode](docs/validation.md#measure-without-a-budget).

The [CPU suite](plans/cpu.json) requires Python 3.11+, PyTorch and `z3` on your `PATH` in addition to Lean and Lake. Development used Z3 5.5.0.

```sh
python3 -m tools.audit run plans/cpu.json out/cpu
```

Open `out/cpu/report.md`. The suite deliberately tests numerical boundaries and may exit with code 2. The [verdict guide](docs/validation.md) distinguishes hard failures, budget overruns and inconclusive results.

To regenerate the judgments and certificates from the recorded values, run the following command even if the audit found a failure.

```sh
python3 -m tools.audit verify out/cpu
```

A successful replay means the archive agrees with the recomputed results. The original findings stay in the report.

For hardware runs, choose a [CUDA](plans/cuda.json) or [Ascend](plans/ascend.json) plan. The [workflow guide](docs/workflow.md) covers custom adapters, remote execution and a [blind search](plans/blind.json) that uses device feedback without solver hints. A device certificate checks the supplied observations. Proving that a compiled kernel implements a particular model is a separate obligation.

## Check the project

```sh
./verify.sh
```

This rechecks the core Lean modules, archived witnesses and Python tests on the host. Check the test summary for skips if Z3 or PyTorch is unavailable.

The optional [Mathlib project](theory/) contains the real-valued sampling laws and a proof of the exponential bounds used for logits. Prepare its cache before the first run.

```sh
(cd theory && lake exe cache get)
./verify.sh --theory
```

### Adaptive CDF and RNG budgets

See [adaptive arithmetic and random-bit bounds](docs/adaptive.md) for conditional Lean proofs, an exact-rational reference, and executable tests.
