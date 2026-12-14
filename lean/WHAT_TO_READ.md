# Reading the variational water-filling and reflection-formula theorem

[WaterFilling.exact_pulse_energy_infimum_and_outer_schur](RegistryChallenge.lean) is the sole comparison. The [proof](RegistrySolution.lean) formalizes the variational water-filling core and right-half-plane contraction and real-axis slope properties of the explicit reflection formula in Section 4 (Theorem 4.1, Eqs. (4.1)–(4.3)) of [*Time-Varying Wave Absorption and Broadband Matching Obey Exact Universal Causal Limits*](https://doi.org/10.5281/zenodo.25172408). See the [public v1.03 source](https://github.com/david44hello/paper_time-varying-wave-absorption-causal-limits/blob/v1.03/causal_limits_S018_v1.03.tex), lines 434–456.

## Setting and definitions

For a globally measurable spectral density `W : ℝ → ℝ` nonnegative on `(0, ∞)` and a positive multiplier `lam > 0`, define the water-filling attenuation and weighted Rozanov budget functional:
```text
waterFillAtten W lam u = max 0 (Real.log (u ^ 2 * W u / lam)) / 2
waterFillBudget W lam  = ∫ u in Set.Ioi (0 : ℝ), waterFillAtten W lam u / u ^ 2
```
For a globally measurable nonnegative attenuation `g : ℝ → ℝ` on `(0, ∞)` and `s : ℂ` with `0 < s.re`, define the explicit reflection formula:
```text
outerSchur g s = -Complex.exp (-(2 / π) * ∫ u in Set.Ioi (0 : ℝ), (s * g u) / (s ^ 2 + u ^ 2))
```

## Structure of the theorem

The single compared theorem proves two coupled, unconditional pure-Mathlib parts with zero custom interface structures and zero custom axioms:

1. **Exact variational water-filling minimum, unique positive level, attainment, and reflection-formula contraction/slope at the optimizer (Eqs. (4.1)–(4.3)).** Fix `τ > 0` and any globally measurable `W : ℝ → ℝ` nonnegative on `(0, ∞)` with `IntegrableOn W (Set.Ioi 0)` and `0 < ∫ u in Set.Ioi 0, W u`.
   - From `max 0 (log x) ≤ x` for `x ≥ 0`, `0 ≤ waterFillAtten W lam u / u^2 ≤ W u / (2 * lam)` on `(0, ∞)`, guaranteeing integrability for all `lam > 0`. Dominated convergence gives continuity on `(0, ∞)` and `waterFillBudget W lam → 0` as `lam → ∞`; positive total integral forces `waterFillBudget W lam → +∞` as `lam → 0⁺` and strict decrease wherever the budget is positive, yielding a unique `lam > 0` with `waterFillBudget W lam = π * τ`.
   - At that unique positive `lam`, `gStar := waterFillAtten W lam` is globally measurable, nonnegative on `(0, ∞)`, weighted-integrable (`IntegrableOn (gStar / u^2) (Set.Ioi 0)`), and satisfies the budget equality `π * τ`. Integrating the internal pointwise inequality `min W (lam / u^2) + 2 lam (gStar / u^2) ≤ W exp(-2 g) + 2 lam (g / u^2)` establishes `∫_0^∞ min(W, lam / u^2) ≤ ∫_0^∞ W exp(-2 g)` for every globally measurable `g ≥ 0` on `(0, ∞)` with integrable `g / u^2` of integral `≤ π * τ`, with exact attainment at `gStar`.
   - Applying Part 2 to `gStar` yields `‖outerSchur gStar s‖ ≤ 1` for every `0 < s.re` and `((outerSchur gStar σ).re + 1) / σ → 2 * τ` as `σ → 0⁺`.
2. **General reflection-formula contraction and positive real-axis slope law (Eq. (4.3)).** For any `τ > 0` and any globally measurable `g : ℝ → ℝ` nonnegative on `(0, ∞)` with `IntegrableOn (fun u => g u / u^2) (Set.Ioi 0)` and `∫ u in Set.Ioi 0, g u / u^2 = π * τ`, domination `0 ≤ g u / (1 + u^2) ≤ g u / u^2` on `(0, ∞)` supplies integrability of the complex reflection kernel for every `0 < s.re` without a separate `g / (1 + u^2)` hypothesis. Nonnegativity of `Re(s / (s^2 + u^2))` yields `‖outerSchur g s‖ ≤ 1`, and dominated convergence on `J(σ) = ∫_0^∞ g(u) / (σ^2 + u^2) du → π * τ` yields `((outerSchur g σ).re + 1) / σ → 2 * τ` as `σ → 0⁺`.

## Scope boundary and supporting library

This comparison covers the variational water-filling minimum, uniqueness of the positive level `lam`, admissibility and exact attainment by `gStar`, and the right-half-plane magnitude bound and positive real-axis slope of the explicit reflection formula `outerSchur`. Holomorphy and outerness of `outerSchur` on `Re s > 0`, almost-everywhere boundary modulus limits `|r(iu)| = e^{-g*(u)}` of the Poisson integral, identifying `W` with `(1/π)|f̂(u)|²` for a time-domain pulse `f ∈ L²(ℝ)`, positive-realness of `Y(s) - 1/(τ s)` via the Cayley transform and Herglotz atom decomposition, physical LTV-to-LTI unknown-arrival domination and shunt realization (Section 3), and Sections 2 and 5–7 (Theorems 2.1–2.2, 3.1–3.3, 5.1–5.4, 6.1–6.3, 7.2, Propositions 3.4 and 7.1, Corollaries 5.3 and 6.2) remain outside this comparison.

The [claim map](CLAIM_MAP.tsv) lists the compared theorem plus 13 separate supporting declarations in `CausalLimits`: 11 unconditional supporting theorems across Sections 2–7 (`t01`, `t03`–`t12`), 1 partially typed theorem (`t02` over `FullWavelengthPulseData`), and 1 constructive non-vacuity witness (`nv_fullWavelengthPulseData`). The compared [proof](RegistrySolution.lean) imports only Mathlib and does not import `CausalLimits`.

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice, and quotient soundness. The independent statement module [RegistryChallenge.lean](RegistryChallenge.lean) has one deliberate placeholder warning and is excluded from proof replay; the solution and supporting library compile with zero warnings and zero open proofs. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time, and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory covers the public, server, and private parts of the 16 proof modules (`CausalLimits`, its 14 submodules, and `RegistrySolution`). All 468 requested safe names (467 distinct safe names, with `CausalLimits.filledBandBeta.eq_1` listed twice; 373 private) were covered with 0 missing and 0 skipped.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (52,809 declarations), `con-leche` (52,812 declarations), `con-ron` (52,812 declarations), and bundled NanoDa (54,914 declarations). The script passes each of `con-leche` and `con-ron` the export file alone; both run in their default verified mode (reported as `--verified`).

For a seventh run, pass `CausalLimits_export.ndjson.nanoda.json` from the new run directory under `.lake/kernel_replay/` to standalone NanoDa 0.4.32. In the separate batch procedure with the default single batch, the corresponding file is `batches/all/export.ndjson.nanoda.json` relative to the run directory. The two NanoDa runs use different versions of the same checker. All seven export runs passed on export `8629878ca9449f226a5e1fcf97d7f0026ae98304c8a3fd3204d505e69ad8a94d` (52,812 declaration records, 405,853,618 bytes). Both versions of NanoDa reported 54,914 declarations, zero type-checking errors, and one separate pretty-printer diagnostic (`"Unable to print axioms"`). The Lean probes list the axioms directly.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
