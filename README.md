# Exact variational water-filling minimum, unique positive level, and contraction and real-part slope of the explicit reflection formula

For any globally measurable spectral density `W : ℝ → ℝ` nonnegative on `(0, ∞)` with `IntegrableOn W (Set.Ioi 0)` and positive total integral, and any budget `τ > 0`, Lean proves the existence and uniqueness of the positive water-filling level `λ > 0` solving `waterFillBudget W λ = π τ`, proves admissibility and exact variational attainment at `g* = waterFillAtten W λ`, and establishes the right-half-plane magnitude bound `‖r(s)‖ ≤ 1` and positive real-axis slope `(Re r(σ) + 1) / σ → 2 τ` of the explicit reflection formula `r = outerSchur`, formalizing the analytic water-filling core of [Section 4, Theorem 4.1](https://doi.org/10.5281/zenodo.25172408).

| Component | Verified result |
|---|---|
| Unique positive water-filling level (Eq. (4.2)) | For every globally measurable `W ≥ 0` on `(0, ∞)` with `IntegrableOn W (Set.Ioi 0)` and `0 < ∫_0^∞ W`, and every `τ > 0`, there exists a unique `λ > 0` solving `∫_0^∞ max(0, ln(u² W(u) / λ)) / (2 u²) du = π τ`. |
| Admissibility & variational minimum (Eq. (4.1)) | At that unique `λ > 0`, `g*(u) = max(0, ln(u² W(u) / λ)) / 2` is globally measurable, nonnegative on `(0, ∞)`, weighted-integrable with `∫_0^∞ g*(u) / u² du = π τ`, attains `∫_0^∞ W(u) exp(-2 g*(u)) du = ∫_0^∞ min(W(u), λ / u²) du`, and minimizes `∫_0^∞ W(u) exp(-2 g(u)) du` over all globally measurable `g ≥ 0` on `(0, ∞)` with integrable `g / u²` of integral `≤ π τ`. |
| Reflection-formula contraction & slope (Eq. (4.3)) | Both at `g*` and for every globally measurable `g ≥ 0` on `(0, ∞)` with integrable `g / u²` of integral `π τ`, `r(s) = -exp(-(2/π) ∫_0^∞ s g(u) / (s² + u²) du)` satisfies `‖r(s)‖ ≤ 1` for every `Re s > 0` and `(Re r(σ) + 1) / σ → 2 τ` as `σ → 0⁺`. |

[Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [Guide](lean/WHAT_TO_READ.md) · [How to verify](lean/README.md)

The sole comparison covers `WaterFilling.exact_pulse_energy_infimum_and_outer_schur` (the variational water-filling minimum, unique positive level, exact attainment at `g*`, and right-half-plane contraction and positive real-axis slope of `outerSchur` in Section 4, Theorem 4.1). Holomorphy and outerness of `outerSchur` on `Re s > 0`, almost-everywhere boundary modulus limits `|r(iu)| = e^{-g*(u)}`, identifying `W` with `(1/π)|f̂(u)|²` for `f ∈ L²(ℝ)`, Cayley/Herglotz positive-realness of `Y(s) - 1/(τ s)`, physical LTV-to-LTI unknown-arrival domination and shunt realization (Section 3), and Sections 2 and 5–7 remain outside it. The [supporting library](lean/CLAIM_MAP.tsv) contains 13 separate declarations (11 unconditional supporting theorems, 1 partially typed theorem over `FullWavelengthPulseData`, and 1 constructive non-vacuity witness).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
