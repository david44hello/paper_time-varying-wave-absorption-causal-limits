# Reading the exact water-filling, holomorphic outer Schur, and Poisson boundary theorem

[WaterFillingTarget.exact_water_filling_holomorphic_outer_schur_and_boundary_realization](RegistryChallenge.lean) is the sole comparison. The [proof](RegistrySolution.lean) formalizes Section 4, Theorem 4.1, Eqs. (4.1)–(4.3) of [*Time-Varying Wave Absorption and Broadband Matching Obey Exact Universal Causal Limits*](https://doi.org/10.5281/zenodo.25172408) ([Hexagon](https://hexagonmath.org/2612.01883)). See the [public v1.03 source](https://github.com/david44hello/paper_time-varying-wave-absorption-causal-limits/blob/ea8dd35c66b6328b45ee4993215bd384be9d7a69/causal_limits_S018_v1.03.tex), lines 434–456.

## Setting and Mathlib primitives

The compared statement in [RegistryChallenge.lean](RegistryChallenge.lean) imports only Mathlib (`Mathlib.Analysis.Calculus.Deriv.Basic`, `Mathlib.Analysis.Complex.Basic`, `Mathlib.Analysis.SpecialFunctions.Log.Basic`, `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`, `Mathlib.MeasureTheory.Integral.Bochner.Basic`, `Mathlib.MeasureTheory.Integral.IntegrableOn`, `Mathlib.MeasureTheory.Measure.Lebesgue.Basic`, `Mathlib.Order.Filter.AtTopBot.Basic`) and uses zero custom definitions, zero custom interface structures, and zero custom axioms.

The [proof](RegistrySolution.lean) uses the same eight Mathlib public imports and privately imports only the unconditional modules `WaterFilling.Core` and `WaterFilling.HolomorphicBoundary`, plus `Mathlib.Tactic.Ring`.

## Structure of the theorem and proof

1. **Exact variational water-filling minimum, unique positive level, and attainment (`WaterFilling.Core`, Eqs. (4.1)–(4.2)).**
   - Proves continuity, strict monotonicity, and boundary limits (`0` as `lam → ∞`, `+∞` as `lam → 0⁺`) of the Rozanov budget functional `Φ_W(lam) = ∫_0^∞ max(0, log(u^2 W(u) / lam)) / (2 u^2) du`, yielding a unique `lam > 0` with `Φ_W(lam) = π τ`.
   - Proves the pointwise Fenchel–Young water-filling lower bound `min(W, lam / u^2) + lam max(0, log(u^2 W / lam)) / u^2 ≤ W exp(-2 g) + 2 lam g / u^2`, integrates over `(0, ∞)` to deduce global variational optimality over all admissible `g ≥ 0`, and verifies exact attainment at `g*`.
2. **Holomorphy, nonvanishing outerness, contractivity, and real-axis slope on `Re s > 0` (`WaterFilling.Core` & `WaterFilling.HolomorphicBoundary`, Eq. (4.3)).**
   - Uses the factorization `s^2 + u^2 = (s - i u)(s + i u)` to prove uniform local domination `‖((u^2 - s^2) g(u)) / (s^2 + u^2)^2‖ ≤ K g(u) / (1 + u^2)` on open disks inside `Re s > 0`, applying parametric differentiation under the integral sign to establish `DifferentiableOn ℂ r {s | 0 < s.re}`, `r(s) ≠ 0`, and `‖r(s)‖ ≤ 1`.
   - Applies dominated convergence along the positive real axis `σ → 0⁺` to obtain the exact Rozanov/Bode–Fano slope `((r(σ)).re + 1) / σ → 2 τ`.
3. **Pointwise Poisson-kernel boundary attenuation and reflected-energy infimum attainment (`WaterFilling.HolomorphicBoundary`, Theorem 4.1).**
   - Splits `Re(s / (s^2 + u^2)) = (1/2) (σ / (σ^2 + (u - ω)^2) + σ / (σ^2 + (u + ω)^2))` at `s = σ + i ω` (`ω > 0`).
   - Squeezes the mirror term and the far tail `|u - ω| > δ` directly against `O(σ) ∫_0^∞ g(u)/u^2 du → 0`, and integrates the near Poisson kernel via `∫_{ω-δ}^{ω+δ} σ / (σ^2 + (u - ω)^2) du = 2 arctan(δ / σ) → π`, proving `‖r(σ + i ω)‖ → exp(-g(ω))` at every continuity point `ω > 0`.
   - Proves `ContinuousAt g* ω` at every continuity point `ω > 0` of `W` (including zeros `W(ω) = 0`, where `g* ≡ 0` locally), yielding `W(ω) ‖r*(σ + i ω)‖^2 → min(W(ω), lam / ω^2)` and dominated-convergence convergence of `∫_0^∞ W(u) ‖r*(σ + i u)‖^2 du` to the exact global variational infimum for every a.e.-continuous `W`.

## Scope boundary

Identifying `W` with `(1/π)|f̂(u)|^2` for a time-domain pulse `f ∈ L^2(ℝ)`, positive-realness of `Y(s) - 1/(τ s)` via the Cayley transform and Herglotz atom decomposition, physical LTV-to-LTI unknown-arrival domination and shunt realization (Section 3), and Sections 2 and 5–7 remain outside this comparison.

The [claim map](CLAIM_MAP.tsv) lists the sole compared theorem together with 6 unconditional component declarations in `WaterFilling`.

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice, and quotient soundness. The independent statement module [RegistryChallenge.lean](RegistryChallenge.lean) has one deliberate placeholder warning (line 82 / line 133) and is excluded from proof replay; the solution and component library compile with zero warnings and zero open proofs. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time, and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory covers the public, server, and private parts of the 4 proof modules (`WaterFilling`, its 2 submodules `Core` and `HolomorphicBoundary`, and `RegistrySolution`; 3 replayed modules and 1 confirmed declaration-free parent `WaterFilling`). All 54 requested safe names (54 distinct safe names; 41 private) were covered with 0 missing and 0 skipped unsafe/partial declarations.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (40,883 declarations), `con-leche` (40,886 declarations), `con-ron` (40,886 declarations), and bundled NanoDa (42,776 declarations). The script passes each of `con-leche` and `con-ron` the export file alone; both run in their default verified mode (reported as `--verified`).

For a seventh run, pass `WaterFilling_export.ndjson.nanoda.json` from the new run directory under `.lake/kernel_replay/` to standalone NanoDa 0.4.32. In the separate batch procedure with the default single batch, the corresponding file is `batches/all/export.ndjson.nanoda.json` relative to the run directory. The two NanoDa runs use different versions of the same checker. All seven export runs passed on export `64c66e220beeb635bedec10b99f6723c67808d326c05d457026db267a49b9d46` (40,886 declaration records, 256,826,848 bytes). Both versions of NanoDa reported 42,776 declarations, zero type-checking errors, and one separate pretty-printer diagnostic (`"Unable to print axioms"`). The Lean probes list the axioms directly (`7` declarations all use `[propext, Classical.choice, Quot.sound]`).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
