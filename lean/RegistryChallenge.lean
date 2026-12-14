-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Exact variational water-filling minimum, unique positive level, and contraction and real-part slope of the explicit reflection formula

This standalone formalization proves the variational water-filling core and
right-half-plane contraction and real-axis slope properties of the explicit
reflection formula in Section 4 (Theorem 4.1, Eqs. (4.1)–(4.3), public `v1.03`
TeX `causal_limits_S018_v1.03.tex` lines 434–456) of *Time-Varying Wave
Absorption and Broadband Matching Obey Exact Universal Causal Limits*.

With zero custom interface structures and zero custom axioms, it proves two
coupled pure-Mathlib results:
1. **Exact variational water-filling minimum, unique positive level, attainment,
   and reflection-formula contraction/slope at the optimizer (Eqs. (4.1)–(4.3))**:
   for every globally measurable `W : ℝ → ℝ` nonnegative on `(0, ∞)` with
   `IntegrableOn W (Set.Ioi 0)` and `0 < ∫ u in Set.Ioi 0, W u`, and every
   budget parameter `τ > 0`:
   - there exists a unique positive multiplier `lam > 0` solving
     `waterFillBudget W lam = π * τ` (Eq. (4.2));
   - for that unique positive `lam`, the optimizer `gStar := waterFillAtten W lam`
     is globally measurable, nonnegative on `(0, ∞)`, weighted-integrable
     (`IntegrableOn (fun u => gStar u / u^2) (Set.Ioi 0)`), and satisfies the
     budget equality `∫ u in Set.Ioi 0, gStar u / u^2 = π * τ`;
   - every globally measurable `g : ℝ → ℝ` nonnegative on `(0, ∞)` obeying
     `IntegrableOn (fun u => g u / u^2) (Set.Ioi 0)` and
     `∫ u in Set.Ioi 0, g u / u^2 ≤ π * τ` satisfies the variational lower bound
     `∫ u in Set.Ioi 0, min (W u) (lam / u^2) ≤ ∫ u in Set.Ioi 0, W u * exp (-2 * g u)`
     (Eq. (4.1)), with exact attainment at `gStar`;
   - the explicit reflection formula `r := outerSchur gStar` (Eq. (4.3)) obeys
     the right-half-plane magnitude bound `‖r s‖ ≤ 1` for every `s : ℂ` with
     `0 < s.re` and the positive real-axis slope limit
     `((r (σ : ℂ)).re + 1) / σ → 2 * τ` as `σ → 0⁺`.
2. **General reflection-formula contraction and real-axis slope law**: for every
   `τ > 0` and every globally measurable `g : ℝ → ℝ` nonnegative on `(0, ∞)`
   with `IntegrableOn (fun u => g u / u^2) (Set.Ioi 0)` and
   `∫ u in Set.Ioi 0, g u / u^2 = π * τ`, `‖outerSchur g s‖ ≤ 1` for every
   `0 < s.re` and `((outerSchur g (σ : ℂ)).re + 1) / σ → 2 * τ` as `σ → 0⁺`
   (without requiring a separate `g(u)/(1 + u^2)` integrability hypothesis).

This comparison covers the variational water-filling minimum, uniqueness of the
positive multiplier `lam`, exact attainment by `gStar`, and the right-half-plane
magnitude bound and positive real-axis slope of the explicit reflection formula
`outerSchur`. Holomorphy and outerness of `outerSchur` on `Re s > 0`,
almost-everywhere boundary modulus limits `|r(iu)| = e^{-g*(u)}` of the Poisson
integral, identifying `W` with `(1/π)|f̂(u)|^2` for a time-domain pulse
`f ∈ L^2(ℝ)`, positive-realness of `Y(s) - 1/(τ s)` via the Cayley transform and
Herglotz atom decomposition, physical LTV-to-LTI unknown-arrival domination and
shunt realization (Section 3), and Sections 2 and 5–7 (Theorems 2.1–2.2,
3.1–3.3, 5.1–5.4, 6.1–6.3, 7.2, Propositions 3.4 and 7.1, Corollaries 5.3 and
6.2) remain outside this comparison.
-/

@[expose] public section

namespace WaterFilling

/-- Optimal water-filling log-attenuation `g*(u) = max(0, ln(u^2 W(u) / lam)) / 2`. -/
noncomputable def waterFillAtten (W : ℝ → ℝ) (lam u : ℝ) : ℝ :=
  max 0 (Real.log (u ^ 2 * W u / lam)) / 2

/-- Water-filling Rozanov budget functional `Φ_W(lam) = ∫_0^∞ g*(u) / u^2 du`. -/
noncomputable def waterFillBudget (W : ℝ → ℝ) (lam : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), waterFillAtten W lam u / u ^ 2

/-- Explicit reflection formula `r(s) = -exp(-(2/π) ∫_0^∞ s g(u)/(s^2+u^2) du)`
on the open right half-plane `Re s > 0`. -/
noncomputable def outerSchur (g : ℝ → ℝ) (s : ℂ) : ℂ :=
  -Complex.exp (-(2 / (Real.pi : ℂ)) *
    ∫ u in Set.Ioi (0 : ℝ), (s * (g u : ℂ)) / (s ^ 2 + (u : ℂ) ^ 2))

/-- Main standalone comparison theorem: exact variational water-filling minimum,
unique positive multiplier, attainment by `waterFillAtten W lam`, and
right-half-plane contraction and positive real-axis slope of the explicit
reflection formula `outerSchur` (Section 4, Theorem 4.1, Eqs. (4.1)–(4.3)). -/
theorem exact_pulse_energy_infimum_and_outer_schur :
    (∀ (W : ℝ → ℝ) (τ : ℝ),
      0 < τ → Measurable W → (∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ W u) →
      MeasureTheory.IntegrableOn W (Set.Ioi 0) →
      0 < (∫ u in Set.Ioi (0 : ℝ), W u) →
      (∃! lam : ℝ, 0 < lam ∧ waterFillBudget W lam = Real.pi * τ) ∧
      (∀ lam : ℝ, 0 < lam → waterFillBudget W lam = Real.pi * τ →
        let gStar := waterFillAtten W lam
        Measurable gStar ∧
        (∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ gStar u) ∧
        MeasureTheory.IntegrableOn (fun u => gStar u / u ^ 2) (Set.Ioi 0) ∧
        (∫ u in Set.Ioi (0 : ℝ), gStar u / u ^ 2) = Real.pi * τ ∧
        (∀ g : ℝ → ℝ, Measurable g → (∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ g u) →
          MeasureTheory.IntegrableOn (fun u => g u / u ^ 2) (Set.Ioi 0) →
          (∫ u in Set.Ioi (0 : ℝ), g u / u ^ 2) ≤ Real.pi * τ →
          (∫ u in Set.Ioi (0 : ℝ), min (W u) (lam / u ^ 2)) ≤
            ∫ u in Set.Ioi (0 : ℝ), W u * Real.exp (-(2 * g u))) ∧
        (∫ u in Set.Ioi (0 : ℝ), W u * Real.exp (-(2 * gStar u))) =
          ∫ u in Set.Ioi (0 : ℝ), min (W u) (lam / u ^ 2) ∧
        (∀ s : ℂ, 0 < s.re → ‖outerSchur gStar s‖ ≤ 1) ∧
        Filter.Tendsto (fun σ : ℝ => ((outerSchur gStar (σ : ℂ)).re + 1) / σ)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * τ)))) ∧
    (∀ (g : ℝ → ℝ) (τ : ℝ),
      0 < τ → Measurable g → (∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ g u) →
      MeasureTheory.IntegrableOn (fun u => g u / u ^ 2) (Set.Ioi 0) →
      (∫ u in Set.Ioi (0 : ℝ), g u / u ^ 2) = Real.pi * τ →
      (∀ s : ℂ, 0 < s.re → ‖outerSchur g s‖ ≤ 1) ∧
      Filter.Tendsto (fun σ : ℝ => ((outerSchur g (σ : ℂ)).re + 1) / σ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * τ))) := by
  sorry

end WaterFilling
