-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import WaterFilling.Core
import WaterFilling.HolomorphicBoundary
import Mathlib.Tactic.Ring

/-! # Proof of the Standalone `WaterFillingTarget` Comparison Theorem

Proves `WaterFillingTarget.exact_water_filling_holomorphic_outer_schur_and_boundary_realization`
with zero custom definitions, zero open proofs, and zero custom axioms by privately
importing the unconditional pure-Mathlib modules `WaterFilling.Core` and
`WaterFilling.HolomorphicBoundary`.
-/

@[expose] public section

namespace WaterFillingTarget

open scoped MeasureTheory

/-- Unified zero-custom-definition theorem: exact broadband water-filling
minimum, unique positive level, holomorphic nonvanishing outer Schur
realization on `Re s > 0`, exact real-axis slope `2 * τ`, pointwise Poisson
boundary attenuation realization `‖r(σ + iω)‖ → exp (-g(ω))` at every
continuity point `ω > 0`, and reflected-energy attainment of the global
variational infimum (Section 4, Theorem 4.1, Eqs. (4.1)–(4.3)). -/
theorem exact_water_filling_holomorphic_outer_schur_and_boundary_realization :
    let outerSchur : (ℝ → ℝ) → ℂ → ℂ := fun g s =>
      -Complex.exp (-(2 / (Real.pi : ℂ)) *
        ∫ u in Set.Ioi (0 : ℝ), (s * (g u : ℂ)) / (s ^ 2 + (u : ℂ) ^ 2))
    (∀ (W : ℝ → ℝ) (τ : ℝ),
      0 < τ → Measurable W → (∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ W u) →
      MeasureTheory.IntegrableOn W (Set.Ioi 0) →
      0 < (∫ u in Set.Ioi (0 : ℝ), W u) →
      let atten : ℝ → ℝ → ℝ := fun lam u => max 0 (Real.log (u ^ 2 * W u / lam)) / 2
      let budget : ℝ → ℝ := fun lam => ∫ u in Set.Ioi (0 : ℝ), atten lam u / u ^ 2
      (∃! lam : ℝ, 0 < lam ∧ budget lam = Real.pi * τ) ∧
      (∀ lam : ℝ, 0 < lam → budget lam = Real.pi * τ →
        let gStar := atten lam
        let rStar := outerSchur gStar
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
        DifferentiableOn ℂ rStar {s : ℂ | 0 < s.re} ∧
        (∀ s : ℂ, 0 < s.re → rStar s ≠ 0 ∧ ‖rStar s‖ ≤ 1) ∧
        Filter.Tendsto (fun σ : ℝ => ((rStar (σ : ℂ)).re + 1) / σ)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * τ)) ∧
        (∀ ω : ℝ, 0 < ω → ContinuousAt W ω →
          Filter.Tendsto (fun σ : ℝ => ‖rStar ((σ : ℂ) + (ω : ℂ) * Complex.I)‖)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-gStar ω))) ∧
          Filter.Tendsto (fun σ : ℝ => W ω * ‖rStar ((σ : ℂ) + (ω : ℂ) * Complex.I)‖ ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (min (W ω) (lam / ω ^ 2)))) ∧
        ((∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))), ContinuousAt W u) →
          Filter.Tendsto
            (fun σ : ℝ => ∫ u in Set.Ioi (0 : ℝ), W u * ‖rStar ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2)
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (∫ u in Set.Ioi (0 : ℝ), min (W u) (lam / u ^ 2)))))) ∧
    (∀ (g : ℝ → ℝ) (τ : ℝ),
      0 < τ → Measurable g → (∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ g u) →
      MeasureTheory.IntegrableOn (fun u => g u / u ^ 2) (Set.Ioi 0) →
      (∫ u in Set.Ioi (0 : ℝ), g u / u ^ 2) = Real.pi * τ →
      let r := outerSchur g
      DifferentiableOn ℂ r {s : ℂ | 0 < s.re} ∧
      (∀ s : ℂ, 0 < s.re → r s ≠ 0 ∧ ‖r s‖ ≤ 1) ∧
      Filter.Tendsto (fun σ : ℝ => ((r (σ : ℂ)).re + 1) / σ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * τ)) ∧
      (∀ ω : ℝ, 0 < ω → ContinuousAt g ω →
        Filter.Tendsto (fun σ : ℝ => ‖r ((σ : ℂ) + (ω : ℂ) * Complex.I)‖)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-g ω))))) := by
  have hCore := WaterFilling.exact_pulse_energy_infimum_and_outer_schur
  refine ⟨?_, ?_⟩
  · intro W τ hτ hW_meas hW_nn hW_int hW_pos
    have hW := hCore.1 W τ hτ hW_meas hW_nn hW_int hW_pos
    refine ⟨hW.1, fun lam hlam hbud => ?_⟩
    obtain ⟨hgStar_meas, hgStar_nn, hgStar_int, hbud_eq, hmin_lb, hmin_eq, hr_le, hr_slope⟩ :=
      hW.2 lam hlam hbud
    have hr_diff := WaterFilling.outerSchur_differentiableOn
      (WaterFilling.waterFillAtten W lam) hgStar_meas hgStar_nn hgStar_int
    refine ⟨hgStar_meas, hgStar_nn, hgStar_int, hbud_eq, hmin_lb, hmin_eq, hr_diff,
      fun s hs => ⟨WaterFilling.outerSchur_ne_zero _ s, hr_le s hs⟩,
      hr_slope, ?_, ?_⟩
    · intro ω hω hW_cont
      have hg_cont := WaterFilling.waterFillAtten_continuousAt W lam ω hlam hω hW_nn hW_cont
      have hmod := WaterFilling.outerSchur_boundary_modulus_tendsto
        (WaterFilling.waterFillAtten W lam) hgStar_meas hgStar_nn hgStar_int ω hω hg_cont
      refine ⟨hmod, ?_⟩
      have hsq := (hmod.pow 2).const_mul (W ω)
      have hlim : W ω * (Real.exp (-WaterFilling.waterFillAtten W lam ω)) ^ 2 =
          min (W ω) (lam / ω ^ 2) := by
        rw [← Real.exp_nat_mul]
        have h2 : (2 : ℕ) * (-WaterFilling.waterFillAtten W lam ω) =
            -(2 * WaterFilling.waterFillAtten W lam ω) := by push_cast; ring
        rw [h2]
        exact WaterFilling.t07_atten_eq_min W lam ω (hW_nn ω hω) hω hlam
      rwa [hlim] at hsq
    · intro hW_ae_cont
      exact WaterFilling.waterFill_energy_tendsto W lam hlam hW_meas hW_nn hW_int
        hgStar_meas hgStar_nn hgStar_int hr_diff hr_le hW_ae_cont
  · intro g τ hτ hg_meas hg_nn hg_int hg_eq
    have hg := hCore.2 g τ hτ hg_meas hg_nn hg_int hg_eq
    exact ⟨WaterFilling.outerSchur_differentiableOn g hg_meas hg_nn hg_int,
      fun s hs => ⟨WaterFilling.outerSchur_ne_zero g s, hg.1 s hs⟩,
      hg.2,
      fun ω hω hg_cont =>
        WaterFilling.outerSchur_boundary_modulus_tendsto g hg_meas hg_nn hg_int ω hω hg_cont⟩

end WaterFillingTarget
