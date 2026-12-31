# Long gaps in sums of two squares with binomial and Catalan summands

Lean 4 formalization accompanying the paper by Haoqian Pan.

Let $U$ consist of the central binomial coefficients, the Catalan numbers and the middle entries in the odd rows of Pascal's triangle. For fixed $h \ge 1$, consider the integers representable as a sum of two squares and at most $h$ terms of $U$. The terms may come from different sequences, and repetitions are allowed.

For $0 < \delta < 2^{-h}$ and $\varepsilon > 0$, every sufficiently large interval $[X,2X]$ contains at least $\lceil X^{1-\varepsilon}\rceil$ pairwise disjoint intervals of length $H = \lfloor(\log X)^\delta\rfloor$ avoiding all such representations. For any $1 \le q \le H$ and any residue class modulo $q$, their starting points can be chosen in arithmetic progression in that class.

## Where to start

[SunGaps.lean](Gaps/SunGaps.lean) defines the set of allowed summands, including zero for padding. [Layers.lean](Gaps/Layers.lean) defines `Ratio.Gap.Grid`, the simultaneous progression from which the residue-class result follows.

| Paper | Lean declaration | Source |
| --- | --- | --- |
| Theorem 1.1 | `Ratio.sun_grid` | [SunGaps](Gaps/SunGaps.lean) |
| Corollary 1.2 | `Ratio.many_blocks` | [Consequences](Gaps/Consequences.lean) |
| Theorem 1.3, varying parameters | `Ratio.mixed_grid` | [SunGaps](Gaps/SunGaps.lean) |
| Proposition 2.1, covering criterion | `Ratio.Gap.grids` | [GapMain](Gaps/GapMain.lean) and [hypotheses](Gaps/Bands.lean) |
| Proposition 3.1, real frequencies | `CommonPrime.prime_reciprocal_real` | [RealFrequency](Src/RealFrequency.lean) |
| Proposition 3.3, common prime divisors | `CommonPrime.mixed_unconditional` | [Unconditional](Src/Unconditional.lean) |
| Two summands, prescribed length and residue class | `Ratio.common_blocks` | [Consequences](Gaps/Consequences.lean) |

The proof uses the integer-frequency estimate for the common-prime argument. The formalization of Lemma 3.2 uses ultrafilter limits and continuous test functions. The covering argument counts finite assignments to obtain the union bound.

## Reproduce the checks

Use Linux with Git, Bash, Python 3, GNU coreutils and [Elan](https://github.com/leanprover/elan). The project pins Lean 4.24.0 and Mathlib v4.24.0. The first run needs network access to fetch dependencies.

```bash
git clone https://github.com/tomcatpyr/long-gaps-lean.git
cd long-gaps-lean
sha256sum -c SHA256SUMS
lake update
lake exe cache get
lake build Batteries.Tactic.Lemma
lake env bash verify.sh
lake env bash verify-gaps.sh
```

Run the two scripts in order. [verify.sh](verify.sh) compiles 52 modules in a fresh build directory and checks 58 axiom reports. [verify-gaps.sh](verify-gaps.sh) uses the most recent successful base build to compile 12 additional modules and check 30 reports. The expected final lines are `PASS | full clean build` and `PASS | gaps clean build`, respectively.

The scripts run Lean at trust level zero with warnings treated as errors. The audits allow only `propext`, `Classical.choice` and `Quot.sound`. To inspect the exact statements and dependencies, see [Audit.lean](Src/Audit.lean) and [GapAudit.lean](Gaps/GapAudit.lean). The scripts write the corresponding reports to `Audit.log` and `GapAudit.log` in the build directories printed during the run.

The checks concern the stated Lean propositions. They do not establish bibliographic priority or give a numerical threshold for the asymptotic results.

## Third-party sources

The modules under `Src/PrimeNumberTheoremAnd/` come from [Prime Number Theorem and More](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/f54d1f4edb45b91da4392df975451427d10c4122), organized by Alex Kontorovich and Terence Tao. The local [Wiener.lean](Src/PrimeNumberTheoremAnd/Wiener.lean) retains the proved prefix through `WeakPNT`. See the [upstream license](LICENSE-PNT), [citation metadata](CITATION-PNT.cff) and [module list](pnt-modules.txt).

## Preparation note

AI assistance was used in developing the proofs, writing Lean code and preparing the manuscript.
