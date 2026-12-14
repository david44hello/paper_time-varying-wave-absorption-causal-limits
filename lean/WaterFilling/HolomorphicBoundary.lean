-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WaterFilling.Core
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Holomorphy, Nonvanishing Outerness, Poisson Boundary Realization, and Reflected-Energy Infimum Attainment

Establishes the analytic bridge for `WaterFilling.outerSchur`:
1. `outerSchur_differentiableOn`: complex differentiability (`DifferentiableOn ℂ`) on the
   open right half-plane `{s : ℂ | 0 < s.re}` via dominated differentiation under the integral sign.
2. `outerSchur_ne_zero`: nonvanishing (`outerSchur g s ≠ 0`) everywhere on `{s : ℂ | 0 < s.re}`.
3. `outerSchur_boundary_modulus_tendsto`: exact Poisson-kernel boundary attenuation limit
   `‖outerSchur g (σ + ω * I)‖ → exp (-g ω)` as `σ → 0⁺` at every continuity point `ω > 0` of `g`.
4. `waterFillAtten_continuousAt` & `waterFill_energy_tendsto`: continuity of the water-filling
   optimizer `waterFillAtten W lam` at every continuity point `ω > 0` of `W` (including zeros
   `W ω = 0`), pointwise reflected spectral density realization
   `W ω * ‖rStar (σ + ω * I)‖ ^ 2 → min (W ω) (lam / ω ^ 2)`, and dominated-convergence
   realization of the global variational infimum for every a.e.-continuous `W`.
-/

@[expose] public section

namespace WaterFilling

open scoped MeasureTheory

private lemma integrable_div_one_add_sq {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ g u)
    (hg_int2 : MeasureTheory.IntegrableOn (fun u => g u / u ^ 2) (Set.Ioi 0)) :
    MeasureTheory.IntegrableOn (fun u => g u / (1 + u ^ 2)) (Set.Ioi 0) := by
  refine hg_int2.mono' (by fun_prop : Measurable (fun u => g u / (1 + u ^ 2))).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
  have hg_u : 0 ≤ g u := hg_nn u hu
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left hg_u hu2 (by linarith)

private lemma sq_add_real_sq_ne_zero {s : ℂ} (hs : 0 < s.re) (u : ℝ) :
    s ^ 2 + (u : ℂ) ^ 2 ≠ 0 := by
  have hfac : s ^ 2 + (u : ℂ) ^ 2 = (s - Complex.I * (u : ℂ)) * (s + Complex.I * (u : ℂ)) := by
    ring_nf
    simp [Complex.I_sq]
  rw [hfac]
  apply mul_ne_zero
  · intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  · intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith

private lemma norm_sq_add_real_sq_ge {s : ℂ} {δ M u : ℝ}
    (hδ : 0 < δ) (hsre : δ ≤ s.re) (hsnorm : ‖s‖ ≤ M) (hu : 0 < u) :
    min (δ ^ 2 / (1 + (2 * M + 1) ^ 2)) (1 / 8) * (1 + u ^ 2) ≤ ‖s ^ 2 + (u : ℂ) ^ 2‖ := by
  have hM : 0 ≤ M := le_trans (norm_nonneg s) hsnorm
  have hfac : s ^ 2 + (u : ℂ) ^ 2 = (s - Complex.I * (u : ℂ)) * (s + Complex.I * (u : ℂ)) := by
    ring_nf
    simp [Complex.I_sq]
  rw [hfac, norm_mul]
  have hre1 : δ ≤ ‖s - Complex.I * (u : ℂ)‖ := by
    calc δ ≤ s.re := hsre
      _ = (s - Complex.I * (u : ℂ)).re := by simp
      _ ≤ ‖s - Complex.I * (u : ℂ)‖ := Complex.re_le_norm _
  have hre2 : δ ≤ ‖s + Complex.I * (u : ℂ)‖ := by
    calc δ ≤ s.re := hsre
      _ = (s + Complex.I * (u : ℂ)).re := by simp
      _ ≤ ‖s + Complex.I * (u : ℂ)‖ := Complex.re_le_norm _
  by_cases hle : u ≤ 2 * M + 1
  · have h1 : 1 + u ^ 2 ≤ 1 + (2 * M + 1) ^ 2 := by nlinarith
    have hmul : δ ^ 2 / (1 + (2 * M + 1) ^ 2) * (1 + u ^ 2) ≤ δ ^ 2 := by
      have hpos : 0 < 1 + (2 * M + 1) ^ 2 := by positivity
      calc δ ^ 2 / (1 + (2 * M + 1) ^ 2) * (1 + u ^ 2)
          ≤ δ ^ 2 / (1 + (2 * M + 1) ^ 2) * (1 + (2 * M + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = δ ^ 2 := by field_simp [ne_of_gt hpos]
    calc min (δ ^ 2 / (1 + (2 * M + 1) ^ 2)) (1 / 8) * (1 + u ^ 2)
        ≤ δ ^ 2 / (1 + (2 * M + 1) ^ 2) * (1 + u ^ 2) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ δ ^ 2 := hmul
      _ = δ * δ := by ring
      _ ≤ ‖s - Complex.I * (u : ℂ)‖ * ‖s + Complex.I * (u : ℂ)‖ :=
          mul_le_mul hre1 hre2 (le_of_lt hδ) (le_trans (le_of_lt hδ) hre1)
  · push Not at hle
    have hIu : ‖Complex.I * (u : ℂ)‖ = u := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    have hsub1 : u / 2 ≤ ‖s - Complex.I * (u : ℂ)‖ := by
      have ht := norm_sub_norm_le (Complex.I * (u : ℂ)) s
      rw [norm_sub_rev, hIu] at ht
      linarith
    have hsub2 : u / 2 ≤ ‖s + Complex.I * (u : ℂ)‖ := by
      have ht := norm_sub_norm_le (Complex.I * (u : ℂ)) (-s)
      rw [sub_neg_eq_add, add_comm, norm_neg, hIu] at ht
      linarith
    have h1u : 1 + u ^ 2 ≤ 2 * u ^ 2 := by nlinarith
    calc min (δ ^ 2 / (1 + (2 * M + 1) ^ 2)) (1 / 8) * (1 + u ^ 2)
        ≤ (1 / 8) * (1 + u ^ 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ (1 / 8) * (2 * u ^ 2) := by linarith
      _ = (u / 2) * (u / 2) := by ring
      _ ≤ ‖s - Complex.I * (u : ℂ)‖ * ‖s + Complex.I * (u : ℂ)‖ :=
          mul_le_mul hsub1 hsub2 (by positivity) (le_trans (by positivity) hsub1)

/-- Holomorphy of `outerSchur g` on the open right half-plane `{s : ℂ | 0 < s.re}`
using only `IntegrableOn (fun u => g u / u ^ 2) (Set.Ioi 0)`. -/
public theorem outerSchur_differentiableOn
    (g : ℝ → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ g u)
    (hg_int2 : MeasureTheory.IntegrableOn (fun u => g u / u ^ 2) (Set.Ioi 0)) :
    DifferentiableOn ℂ (outerSchur g) {s : ℂ | 0 < s.re} := by
  have hg_int1 : MeasureTheory.IntegrableOn (fun u => g u / (1 + u ^ 2)) (Set.Ioi 0) :=
    integrable_div_one_add_sq hg_meas hg_nn hg_int2
  intro s₀ hs₀
  apply DifferentiableAt.differentiableWithinAt
  have hδ : 0 < s₀.re / 2 := by linarith [show 0 < s₀.re from hs₀]
  set δ : ℝ := s₀.re / 2
  set M : ℝ := ‖s₀‖ + δ
  set c : ℝ := min (δ ^ 2 / (1 + (2 * M + 1) ^ 2)) (1 / 8)
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact lt_min (by positivity) (by norm_num)
  set K : ℝ := max 1 (M ^ 2) / c ^ 2
  let F : ℂ → ℝ → ℂ := fun s u => (s * (g u : ℂ)) / (s ^ 2 + (u : ℂ) ^ 2)
  let F' : ℂ → ℝ → ℂ := fun s u => (((u : ℂ) ^ 2 - s ^ 2) * (g u : ℂ)) / (s ^ 2 + (u : ℂ) ^ 2) ^ 2
  have hball_re : ∀ s ∈ Metric.ball s₀ δ, δ ≤ s.re ∧ ‖s‖ ≤ M := by
    intro s hs
    have hdist : ‖s - s₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
    have hre_diff : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      simpa using Complex.abs_re_le_norm (s - s₀)
    have hre_ge : δ ≤ s.re := by
      have h1 := (abs_le.mp hre_diff).1
      have hδ_eq : δ = s₀.re / 2 := rfl
      linarith
    have hnorm_le : ‖s‖ ≤ M := by
      have ht := norm_add_le (s - s₀) s₀
      rw [sub_add_cancel] at ht
      linarith
    exact ⟨hre_ge, hnorm_le⟩
  have hF_deriv : HasDerivAt (fun s => ∫ u in Set.Ioi (0 : ℝ), F s u)
      (∫ u in Set.Ioi (0 : ℝ), F' s₀ u) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ)
      (bound := fun u => K * (g u / (1 + u ^ 2))) ?_ ?_ ?_ ?_ ?_ ?_).2
    · refine Filter.Eventually.of_forall fun s => ?_
      have hm : Measurable (fun u : ℝ => F s u) := by fun_prop
      exact hm.aestronglyMeasurable
    · exact t07_schur_kernel_integrable g s₀ hs₀ hg_meas hg_nn hg_int1
    · have hm : Measurable (fun u : ℝ => F' s₀ u) := by fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu s hs
      have ⟨hre_ge, hnorm_le⟩ := hball_re s hs
      have hden := norm_sq_add_real_sq_ge hδ hre_ge hnorm_le hu
      have hden_pos : 0 < c * (1 + u ^ 2) := by positivity
      have hnum : ‖(u : ℂ) ^ 2 - s ^ 2‖ ≤ max 1 (M ^ 2) * (1 + u ^ 2) := by
        calc ‖(u : ℂ) ^ 2 - s ^ 2‖
            ≤ ‖(u : ℂ) ^ 2‖ + ‖s ^ 2‖ := norm_sub_le _ _
          _ = u ^ 2 + ‖s‖ ^ 2 := by
              rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          _ ≤ u ^ 2 + M ^ 2 := by
              have : ‖s‖ ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [norm_nonneg s]) hnorm_le
              linarith
          _ ≤ max 1 (M ^ 2) * (1 + u ^ 2) := by
              have h1 : (1 : ℝ) ≤ max 1 (M ^ 2) := le_max_left _ _
              have h2 : M ^ 2 ≤ max 1 (M ^ 2) := le_max_right _ _
              nlinarith [sq_nonneg u]
      have hg_u : 0 ≤ g u := hg_nn u hu
      have hsq_den : (c * (1 + u ^ 2)) ^ 2 ≤ ‖s ^ 2 + (u : ℂ) ^ 2‖ ^ 2 :=
        sq_le_sq' (by linarith) hden
      dsimp only [F']
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg_u]
      calc ‖(u : ℂ) ^ 2 - s ^ 2‖ * g u / ‖s ^ 2 + (u : ℂ) ^ 2‖ ^ 2
          ≤ (max 1 (M ^ 2) * (1 + u ^ 2)) * g u / (c * (1 + u ^ 2)) ^ 2 := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right hnum hg_u) (by positivity) hsq_den
        _ = K * (g u / (1 + u ^ 2)) := by
            dsimp only [K]
            have h1u : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
            field_simp [ne_of_gt hc_pos, h1u]
    · exact hg_int1.const_mul K
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u _ s hs
      have ⟨hre_ge, _⟩ := hball_re s hs
      have hne : s ^ 2 + (u : ℂ) ^ 2 ≠ 0 := sq_add_real_sq_ne_zero (lt_of_lt_of_le hδ hre_ge) u
      have hd1 : HasDerivAt (fun z : ℂ => z * (g u : ℂ)) (1 * (g u : ℂ)) s :=
        (hasDerivAt_id s).mul_const (g u : ℂ)
      have hd2 : HasDerivAt (fun z : ℂ => z ^ 2 + (u : ℂ) ^ 2) (2 * s ^ 1) s := by
        simpa using ((hasDerivAt_pow 2 s).add_const ((u : ℂ) ^ 2))
      have hd := hd1.div hd2 hne
      convert hd using 1
      ring
  have hexp_deriv : HasDerivAt (outerSchur g)
      (-(Complex.exp (-(2 / (Real.pi : ℂ)) * ∫ u in Set.Ioi (0 : ℝ), F s₀ u) *
        (-(2 / (Real.pi : ℂ)) * ∫ u in Set.Ioi (0 : ℝ), F' s₀ u))) s₀ := by
    unfold outerSchur
    exact ((hF_deriv.const_mul (-(2 / (Real.pi : ℂ)))).cexp).neg
  exact hexp_deriv.differentiableAt

/-- Nonvanishing (outer function property) of `outerSchur g` everywhere on `ℂ`. -/
public theorem outerSchur_ne_zero (g : ℝ → ℝ) (s : ℂ) : outerSchur g s ≠ 0 := by
  unfold outerSchur
  exact neg_ne_zero.mpr (Complex.exp_ne_zero _)

private lemma schur_kernel_re_poisson (σ ω u : ℝ) (hσ : 0 < σ) :
    let s : ℂ := (σ : ℂ) + (ω : ℂ) * Complex.I
    ((s * (1 : ℂ)) / (s ^ 2 + (u : ℂ) ^ 2)).re =
      (1 / 2) * (σ / (σ ^ 2 + (u - ω) ^ 2) + σ / (σ ^ 2 + (u + ω) ^ 2)) := by
  intro s
  have h1 : (σ : ℂ) + ((ω : ℂ) - (u : ℂ)) * Complex.I ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have h2 : (σ : ℂ) + ((ω : ℂ) + (u : ℂ)) * Complex.I ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hden : s ^ 2 + (u : ℂ) ^ 2 =
      ((σ : ℂ) + ((ω : ℂ) - (u : ℂ)) * Complex.I) * ((σ : ℂ) + ((ω : ℂ) + (u : ℂ)) * Complex.I) := by
    dsimp only [s]
    ring_nf
    simp [Complex.I_sq]
  have hpf : (s * (1 : ℂ)) / (s ^ 2 + (u : ℂ) ^ 2) =
      ((1 / 2 : ℝ) : ℂ) *
        ((((σ : ℂ) + ((ω : ℂ) - (u : ℂ)) * Complex.I)⁻¹) +
          (((σ : ℂ) + ((ω : ℂ) + (u : ℂ)) * Complex.I)⁻¹)) := by
    rw [hden, mul_one]
    have hhalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; rfl
    rw [hhalf, inv_eq_one_div, inv_eq_one_div, div_add_div _ _ h1 h2]
    dsimp only [s]
    ring
  rw [hpf, Complex.re_ofReal_mul, Complex.add_re]
  have hinv_re : ∀ a : ℝ, (((σ : ℂ) + (a : ℂ) * Complex.I)⁻¹).re = σ / (σ ^ 2 + a ^ 2) := by
    intro a
    rw [Complex.inv_re]
    simp [Complex.normSq_apply, sq]
  have hsub_c : ((ω : ℂ) - (u : ℂ)) = ((ω - u : ℝ) : ℂ) := by push_cast; rfl
  have hadd_c : ((ω : ℂ) + (u : ℂ)) = ((ω + u : ℝ) : ℂ) := by push_cast; rfl
  rw [hsub_c, hadd_c, hinv_re (ω - u), hinv_re (ω + u)]
  have hsq1 : (ω - u) ^ 2 = (u - ω) ^ 2 := by ring
  have hsq2 : (ω + u) ^ 2 = (u + ω) ^ 2 := by ring
  rw [hsq1, hsq2]

private lemma poisson_mass_Icc (ω δ σ : ℝ) (hδ : 0 < δ) (hσ : 0 < σ) :
    (∫ u in Set.Icc (ω - δ) (ω + δ), σ / (σ ^ 2 + (u - ω) ^ 2)) =
      2 * Real.arctan (δ / σ) := by
  have hle : ω - δ ≤ ω + δ := by linarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  have hderiv : ∀ u ∈ Set.uIcc (ω - δ) (ω + δ),
      HasDerivAt (fun x : ℝ => Real.arctan ((x - ω) / σ))
        (σ / (σ ^ 2 + (u - ω) ^ 2)) u := by
    intro u _
    have hlin : HasDerivAt (fun x : ℝ => (x - ω) / σ) (1 / σ) u := by
      simpa using ((hasDerivAt_id u).sub_const ω).div_const σ
    have hcomp := hlin.arctan
    convert hcomp using 1
    have hne : σ ^ 2 + (u - ω) ^ 2 ≠ 0 := by positivity
    field_simp [ne_of_gt hσ, hne]
  have hint : IntervalIntegrable (fun u : ℝ => σ / (σ ^ 2 + (u - ω) ^ 2))
      MeasureTheory.volume (ω - δ) (ω + δ) := by
    refine ContinuousOn.intervalIntegrable ?_
    intro u _
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.div
      (continuousAt_const.add ((continuousAt_id.sub continuousAt_const).pow 2)) (by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : (ω + δ - ω) / σ = δ / σ := by ring
  have h2 : (ω - δ - ω) / σ = -(δ / σ) := by ring
  rw [h1, h2, Real.arctan_neg]
  ring

private lemma poisson_integrable_Ioi {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ g u)
    (hg_int2 : MeasureTheory.IntegrableOn (fun u => g u / u ^ 2) (Set.Ioi 0))
    {ω σ : ℝ} (hω : 0 < ω) (hσ : 0 < σ) :
    MeasureTheory.IntegrableOn (fun u => (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u) (Set.Ioi 0) := by
  set C : ℝ := max ((2 * ω) ^ 2 / σ) (4 * σ)
  refine (hg_int2.const_mul C).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
  have hg_u : 0 ≤ g u := hg_nn u hu
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hker : σ / (σ ^ 2 + (u - ω) ^ 2) ≤ C / u ^ 2 := by
    by_cases hle : u ≤ 2 * ω
    · have hu0 : 0 < u := hu
      have hu2_le : u ^ 2 ≤ (2 * ω) ^ 2 := by nlinarith
      have hC : (2 * ω) ^ 2 / σ ≤ C := le_max_left _ _
      have h1 : σ / (σ ^ 2 + (u - ω) ^ 2) ≤ 1 / σ := by
        rw [div_le_div_iff₀ (by positivity) hσ]
        nlinarith [sq_nonneg (u - ω)]
      have h2 : 1 / σ ≤ ((2 * ω) ^ 2 / σ) / u ^ 2 := by
        rw [div_le_div_iff₀ hσ hu2]
        have : 1 * u ^ 2 = u ^ 2 := one_mul _
        have h3 : (2 * ω) ^ 2 / σ * σ = (2 * ω) ^ 2 := by field_simp [ne_of_gt hσ]
        linarith
      exact le_trans (le_trans h1 h2) (div_le_div_of_nonneg_right hC (le_of_lt hu2))
    · push Not at hle
      have hsub : u / 2 ≤ u - ω := by linarith
      have hden : u ^ 2 / 4 ≤ σ ^ 2 + (u - ω) ^ 2 := by nlinarith
      have hC : 4 * σ ≤ C := le_max_right _ _
      have h1 : σ / (σ ^ 2 + (u - ω) ^ 2) ≤ (4 * σ) / u ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) hu2]
        nlinarith
      exact le_trans h1 (div_le_div_of_nonneg_right hC (le_of_lt hu2))
  calc (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u
      ≤ (C / u ^ 2) * g u := mul_le_mul_of_nonneg_right hker hg_u
    _ = C * (g u / u ^ 2) := by ring

/-- Pointwise Poisson-kernel boundary attenuation realization: for every measurable
`g ≥ 0` on `(0, ∞)` with `IntegrableOn (fun u => g u / u ^ 2) (Set.Ioi 0)` and every
frequency `ω > 0` where `ContinuousAt g ω`,
`‖outerSchur g (σ + ω * I)‖ → Real.exp (-g ω)` as `σ → 0⁺`. -/
public theorem outerSchur_boundary_modulus_tendsto
    (g : ℝ → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ g u)
    (hg_int2 : MeasureTheory.IntegrableOn (fun u => g u / u ^ 2) (Set.Ioi 0))
    (ω : ℝ) (hω : 0 < ω) (hg_cont : ContinuousAt g ω) :
    Filter.Tendsto (fun σ : ℝ => ‖outerSchur g ((σ : ℂ) + (ω : ℂ) * Complex.I)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-g ω))) := by
  have hg_int1 : MeasureTheory.IntegrableOn (fun u => g u / (1 + u ^ 2)) (Set.Ioi 0) :=
    integrable_div_one_add_sq hg_meas hg_nn hg_int2
  let P1 : ℝ → ℝ := fun σ =>
    (1 / Real.pi) * ∫ u in Set.Ioi (0 : ℝ), (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u
  let P2 : ℝ → ℝ := fun σ =>
    (1 / Real.pi) * ∫ u in Set.Ioi (0 : ℝ), (σ / (σ ^ 2 + (u + ω) ^ 2)) * g u
  have hI2_int : ∀ σ : ℝ, 0 < σ →
      MeasureTheory.IntegrableOn (fun u => (σ / (σ ^ 2 + (u + ω) ^ 2)) * g u) (Set.Ioi 0) := by
    intro σ hσ
    refine (hg_int2.const_mul σ).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hg_u : 0 ≤ g u := hg_nn u hu
    have hu0 : 0 < u := hu
    have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu0
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hden : u ^ 2 ≤ σ ^ 2 + (u + ω) ^ 2 := by nlinarith [hu0, hω]
    calc (σ / (σ ^ 2 + (u + ω) ^ 2)) * g u
        = σ * (g u / (σ ^ 2 + (u + ω) ^ 2)) := by ring
      _ ≤ σ * (g u / u ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hg_u hu2 hden) (le_of_lt hσ)
  have hnorm_eq : ∀ σ : ℝ, 0 < σ →
      ‖outerSchur g ((σ : ℂ) + (ω : ℂ) * Complex.I)‖ = Real.exp (-(P1 σ + P2 σ)) := by
    intro σ hσ
    set s : ℂ := (σ : ℂ) + (ω : ℂ) * Complex.I
    have hsre : 0 < s.re := by simp [s, hσ]
    unfold outerSchur
    rw [norm_neg, Complex.norm_exp]
    congr 1
    have hint := t07_schur_kernel_integrable g s hsre hg_meas hg_nn hg_int1
    have hre_mul : (-(2 / (Real.pi : ℂ)) *
          ∫ u in Set.Ioi (0 : ℝ), (s * (g u : ℂ)) / (s ^ 2 + (u : ℂ) ^ 2)).re =
        -(2 / Real.pi) *
          (∫ u in Set.Ioi (0 : ℝ), (s * (g u : ℂ)) / (s ^ 2 + (u : ℂ) ^ 2)).re := by
      have hcoeff : -(2 / (Real.pi : ℂ)) = ((-(2 / Real.pi) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcoeff, Complex.re_ofReal_mul]
    rw [hre_mul, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    have hpt : ∀ u : ℝ,
        Complex.reCLM ((s * (g u : ℂ)) / (s ^ 2 + (u : ℂ) ^ 2)) =
          (1 / 2) * ((σ / (σ ^ 2 + (u - ω) ^ 2)) * g u + (σ / (σ ^ 2 + (u + ω) ^ 2)) * g u) := by
      intro u
      change ((s * (g u : ℂ)) / (s ^ 2 + (u : ℂ) ^ 2)).re = _
      have hmul : (s * (g u : ℂ)) / (s ^ 2 + (u : ℂ) ^ 2) =
          ((g u : ℝ) : ℂ) * ((s * (1 : ℂ)) / (s ^ 2 + (u : ℂ) ^ 2)) := by ring
      rw [hmul, Complex.re_ofReal_mul, schur_kernel_re_poisson σ ω u hσ]
      ring
    simp_rw [hpt, MeasureTheory.integral_const_mul]
    rw [MeasureTheory.integral_add (poisson_integrable_Ioi hg_meas hg_nn hg_int2 hω hσ)
      (hI2_int σ hσ)]
    dsimp only [P1, P2]
    ring
  -- Mirror term P2 σ → 0
  have hP2_tendsto : Filter.Tendsto P2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    set B : ℝ := ∫ u in Set.Ioi (0 : ℝ), g u / u ^ 2
    have htop : Filter.Tendsto (fun σ : ℝ => (1 / Real.pi) * (σ * B))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hσ0 : Filter.Tendsto (fun σ : ℝ => σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        Filter.tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (hσ0.mul_const B).const_mul (1 / Real.pi)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ0 : 0 < σ := hσ
      refine mul_nonneg (by positivity) ?_
      exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun u hu => by
        have := hg_nn u hu; positivity
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ0 : 0 < σ := hσ
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (∫ u in Set.Ioi (0 : ℝ), (σ / (σ ^ 2 + (u + ω) ^ 2)) * g u)
          ≤ ∫ u in Set.Ioi (0 : ℝ), σ * (g u / u ^ 2) := by
            refine MeasureTheory.setIntegral_mono_on (hI2_int σ hσ0) (hg_int2.const_mul σ)
              measurableSet_Ioi fun u hu => ?_
            have hg_u : 0 ≤ g u := hg_nn u hu
            have hu0 : 0 < u := hu
            have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu0
            have hden : u ^ 2 ≤ σ ^ 2 + (u + ω) ^ 2 := by nlinarith [hu0, hω]
            calc (σ / (σ ^ 2 + (u + ω) ^ 2)) * g u
                = σ * (g u / (σ ^ 2 + (u + ω) ^ 2)) := by ring
              _ ≤ σ * (g u / u ^ 2) :=
                  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hg_u hu2 hden) (le_of_lt hσ0)
        _ = σ * B := MeasureTheory.integral_const_mul σ _
  -- Main Poisson term P1 σ → g ω
  have hP1_tendsto : Filter.Tendsto P1 (nhdsWithin 0 (Set.Ioi 0)) (nhds (g ω)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rcases Metric.continuousAt_iff.mp hg_cont (ε / 2) (by linarith) with ⟨δ₀, hδ₀_pos, hδ₀⟩
    set δ : ℝ := min (δ₀ / 2) (ω / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_le_half : δ ≤ ω / 2 := min_le_right _ _
    let Near : Set ℝ := Set.Icc (ω - δ) (ω + δ)
    let Far : Set ℝ := Set.Ioi (0 : ℝ) \ Near
    have hNear_sub : Near ⊆ Set.Ioi (0 : ℝ) := fun u hu => by
      have : ω - δ ≤ u := hu.1
      show 0 < u
      linarith
    have hUnion : Set.Ioi (0 : ℝ) = Near ∪ Far := (Set.union_sdiff_cancel hNear_sub).symm
    have hDisj : Disjoint Near Far := disjoint_sdiff_self_right
    have hFar_meas : MeasurableSet Far := measurableSet_Ioi.diff measurableSet_Icc
    have hNear_close : ∀ u ∈ Near, |g u - g ω| < ε / 2 := by
      intro u hu
      have hdist : dist u ω < δ₀ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.1, hu.2]
      simpa [Real.dist_eq] using hδ₀ hdist
    -- Limits as σ → 0⁺ for the two error budgets: (2/π) arctan(δ/σ) → 1 and far-tail → 0
    have harctan : Filter.Tendsto (fun σ : ℝ => (2 / Real.pi) * Real.arctan (δ / σ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hinv : Filter.Tendsto (fun σ : ℝ => δ / σ)
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
        have h1 : Filter.Tendsto (fun σ : ℝ => σ⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
          tendsto_inv_nhdsGT_zero
        have h2 := Filter.Tendsto.const_mul_atTop hδ_pos h1
        exact h2.congr fun σ => by ring
      have h3 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hinv).const_mul (2 / Real.pi)
      have hpi1 : 2 / Real.pi * (Real.pi / 2) = 1 := by
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp [hpi]
      rw [hpi1] at h3
      exact h3
    set B : ℝ := ∫ u in Set.Ioi (0 : ℝ), g u / u ^ 2
    have hB_nn : 0 ≤ B := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun u hu => by
      have := hg_nn u hu; positivity
    set Cf : ℝ := ((ω + δ) / δ) ^ 2
    have hCf_nn : 0 ≤ Cf := sq_nonneg _
    have hFar_small : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (1 / Real.pi) * (σ * Cf * B) < ε / 4 := by
      have h0 : Filter.Tendsto (fun σ : ℝ => (1 / Real.pi) * (σ * Cf * B))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hσ0 : Filter.Tendsto (fun σ : ℝ => σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          Filter.tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using ((hσ0.mul_const Cf).mul_const B).const_mul (1 / Real.pi)
      exact h0.eventually (Iio_mem_nhds (by linarith))
    have hMass_small : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        |g ω * ((2 / Real.pi) * Real.arctan (δ / σ) - 1)| < ε / 4 := by
      have h0 : Filter.Tendsto (fun σ : ℝ => |g ω * ((2 / Real.pi) * Real.arctan (δ / σ) - 1)|)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hsub : Filter.Tendsto (fun σ : ℝ => (2 / Real.pi) * Real.arctan (δ / σ) - 1)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa using harctan.sub_const 1
        simpa using (hsub.const_mul (g ω)).abs
      exact h0.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin, hFar_small, hMass_small] with σ hσ hFar_lt hMass_lt
    have hσ0 : 0 < σ := hσ
    have hIntAll := poisson_integrable_Ioi hg_meas hg_nn hg_int2 hω hσ0
    have hIntNear : MeasureTheory.IntegrableOn (fun u => (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u) Near :=
      hIntAll.mono_set hNear_sub
    have hIntFar : MeasureTheory.IntegrableOn (fun u => (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u) Far :=
      hIntAll.mono_set Set.sdiff_subset
    have hSplit : P1 σ =
        (1 / Real.pi) * (∫ u in Near, (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u) +
        (1 / Real.pi) * (∫ u in Far, (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u) := by
      dsimp only [P1]
      rw [hUnion, MeasureTheory.setIntegral_union hDisj hFar_meas hIntNear hIntFar]
      ring
    -- Bound far piece
    have hFar_nn : 0 ≤ (1 / Real.pi) * ∫ u in Far, (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u := by
      refine mul_nonneg (by positivity) ?_
      exact MeasureTheory.setIntegral_nonneg hFar_meas fun u hu => by
        have := hg_nn u hu.1; positivity
    have hFar_le : (1 / Real.pi) * (∫ u in Far, (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u) ≤
        (1 / Real.pi) * (σ * Cf * B) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (∫ u in Far, (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u)
          ≤ ∫ u in Far, (σ * Cf) * (g u / u ^ 2) := by
            refine MeasureTheory.setIntegral_mono_on hIntFar
              ((hg_int2.mono_set Set.sdiff_subset).const_mul (σ * Cf)) hFar_meas fun u hu => ?_
            have hu_pos : 0 < u := hu.1
            have hg_u : 0 ≤ g u := hg_nn u hu_pos
            have hnot_near : u < ω - δ ∨ ω + δ < u := by
              by_contra h
              push Not at h
              exact hu.2 ⟨h.1, h.2⟩
            have hsq_ge : (δ / (ω + δ)) ^ 2 * u ^ 2 ≤ (u - ω) ^ 2 := by
              have hωδ : 0 < ω + δ := by linarith
              have hpos_du : 0 ≤ (δ / (ω + δ)) * u := by positivity
              rcases hnot_near with hlt | hgt
              · have h1 : δ * u ≤ (ω + δ) * (ω - u) := by nlinarith
                have h2 : (δ / (ω + δ)) * u ≤ ω - u := by
                  rw [div_mul_eq_mul_div, div_le_iff₀ hωδ]; linarith
                have h3 : ((δ / (ω + δ)) * u) ^ 2 ≤ (ω - u) ^ 2 :=
                  sq_le_sq' (by linarith) h2
                nlinarith
              · have h1 : δ * u ≤ (ω + δ) * (u - ω) := by nlinarith
                have h2 : (δ / (ω + δ)) * u ≤ u - ω := by
                  rw [div_mul_eq_mul_div, div_le_iff₀ hωδ]; linarith
                have h3 : ((δ / (ω + δ)) * u) ^ 2 ≤ (u - ω) ^ 2 :=
                  sq_le_sq' (by linarith) h2
                nlinarith
            have hker_le : σ / (σ ^ 2 + (u - ω) ^ 2) ≤ (σ * Cf) / u ^ 2 := by
              have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu_pos
              rw [div_le_div_iff₀ (by positivity) hu2]
              have hprod : Cf * ((δ / (ω + δ)) ^ 2 * u ^ 2) = u ^ 2 := by
                dsimp only [Cf]
                have hωδ : ω + δ ≠ 0 := by linarith
                field_simp [ne_of_gt hδ_pos, hωδ]
              have hstep : σ * u ^ 2 ≤ σ * (Cf * (u - ω) ^ 2) := by
                have := mul_le_mul_of_nonneg_left hsq_ge hCf_nn
                rw [hprod] at this
                exact mul_le_mul_of_nonneg_left this (le_of_lt hσ0)
              nlinarith [sq_nonneg σ, mul_nonneg (le_of_lt hσ0) hCf_nn]
            calc (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u
                ≤ ((σ * Cf) / u ^ 2) * g u := mul_le_mul_of_nonneg_right hker_le hg_u
              _ = (σ * Cf) * (g u / u ^ 2) := by ring
        _ = (σ * Cf) * ∫ u in Far, g u / u ^ 2 := MeasureTheory.integral_const_mul _ _
        _ ≤ (σ * Cf) * B := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact MeasureTheory.setIntegral_mono_set hg_int2
              (by
                filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
                have := hg_nn u hu; positivity)
              (Filter.Eventually.of_forall Set.sdiff_subset)
        _ = σ * Cf * B := by ring
    -- Bound near piece against `g ω * ((2/π) * arctan(δ/σ))`
    have hK_int : MeasureTheory.IntegrableOn (fun u : ℝ => σ / (σ ^ 2 + (u - ω) ^ 2)) Near := by
      refine ContinuousOn.integrableOn_Icc ?_
      intro u _
      refine ContinuousAt.continuousWithinAt ?_
      exact continuousAt_const.div
        (continuousAt_const.add ((continuousAt_id.sub continuousAt_const).pow 2)) (by positivity)
    have hMass := poisson_mass_Icc ω δ σ hδ_pos hσ0
    have hNear_diff :
        |(1 / Real.pi) * (∫ u in Near, (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u) -
          g ω * ((2 / Real.pi) * Real.arctan (δ / σ))| ≤ ε / 2 := by
      have heq :
          (1 / Real.pi) * (∫ u in Near, (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u) -
            g ω * ((2 / Real.pi) * Real.arctan (δ / σ)) =
          (1 / Real.pi) * ∫ u in Near, (σ / (σ ^ 2 + (u - ω) ^ 2)) * (g u - g ω) := by
        have hsub_eq :
            (∫ u in Near, (σ / (σ ^ 2 + (u - ω) ^ 2)) * (g u - g ω)) =
              (∫ u in Near, (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u) -
                g ω * (∫ u in Near, σ / (σ ^ 2 + (u - ω) ^ 2)) := by
          have h1 : (fun u => (σ / (σ ^ 2 + (u - ω) ^ 2)) * (g u - g ω)) =
              (fun u => (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u -
                g ω * (σ / (σ ^ 2 + (u - ω) ^ 2))) := by
            ext u; ring
          rw [h1, MeasureTheory.integral_sub hIntNear (hK_int.const_mul (g ω)),
            MeasureTheory.integral_const_mul]
        rw [hsub_eq, hMass]
        ring
      rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
      have hnorm_le : |∫ u in Near, (σ / (σ ^ 2 + (u - ω) ^ 2)) * (g u - g ω)| ≤
          ∫ u in Near, (ε / 2) * (σ / (σ ^ 2 + (u - ω) ^ 2)) := by
        calc |∫ u in Near, (σ / (σ ^ 2 + (u - ω) ^ 2)) * (g u - g ω)|
            = ‖∫ u in Near, (σ / (σ ^ 2 + (u - ω) ^ 2)) * (g u - g ω)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ u in Near, ‖(σ / (σ ^ 2 + (u - ω) ^ 2)) * (g u - g ω)‖ :=
              MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ u in Near, (ε / 2) * (σ / (σ ^ 2 + (u - ω) ^ 2)) := by
              refine MeasureTheory.setIntegral_mono_on
                ((hIntNear.sub (hK_int.const_mul (g ω))).congr
                  (MeasureTheory.ae_of_all _ fun u =>
                    show (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u - g ω * (σ / (σ ^ 2 + (u - ω) ^ 2)) =
                      (σ / (σ ^ 2 + (u - ω) ^ 2)) * (g u - g ω) by ring)).norm
                (hK_int.const_mul (ε / 2)) measurableSet_Icc fun u hu => ?_
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < σ / (σ ^ 2 + (u - ω) ^ 2))]
              have hcl := le_of_lt (hNear_close u hu)
              nlinarith [show 0 < σ / (σ ^ 2 + (u - ω) ^ 2) by positivity]
      have harctan_le : (2 / Real.pi) * Real.arctan (δ / σ) ≤ 1 := by
        have hlt := Real.arctan_lt_pi_div_two (δ / σ)
        have hpi := Real.pi_pos
        rw [div_mul_eq_mul_div, div_le_one hpi]
        linarith
      calc (1 / Real.pi) * |∫ u in Near, (σ / (σ ^ 2 + (u - ω) ^ 2)) * (g u - g ω)|
          ≤ (1 / Real.pi) * ∫ u in Near, (ε / 2) * (σ / (σ ^ 2 + (u - ω) ^ 2)) :=
            mul_le_mul_of_nonneg_left hnorm_le (by positivity)
        _ = (ε / 2) * ((2 / Real.pi) * Real.arctan (δ / σ)) := by
            rw [MeasureTheory.integral_const_mul, hMass]; ring
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left harctan_le (by linarith)
        _ = ε / 2 := mul_one _
    -- Combine near + mass + far errors
    rw [Real.dist_eq, hSplit]
    have htri :
        |(1 / Real.pi) * (∫ u in Near, (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u) +
          (1 / Real.pi) * (∫ u in Far, (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u) - g ω| ≤
        |(1 / Real.pi) * (∫ u in Near, (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u) -
          g ω * ((2 / Real.pi) * Real.arctan (δ / σ))| +
        |g ω * ((2 / Real.pi) * Real.arctan (δ / σ) - 1)| +
        |(1 / Real.pi) * (∫ u in Far, (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u)| := by
      have hdecomp :
          (1 / Real.pi) * (∫ u in Near, (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u) +
            (1 / Real.pi) * (∫ u in Far, (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u) - g ω =
          ((1 / Real.pi) * (∫ u in Near, (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u) -
            g ω * ((2 / Real.pi) * Real.arctan (δ / σ))) +
          g ω * ((2 / Real.pi) * Real.arctan (δ / σ) - 1) +
          (1 / Real.pi) * (∫ u in Far, (σ / (σ ^ 2 + (u - ω) ^ 2)) * g u) := by ring
      rw [hdecomp]
      exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_of_nonneg hFar_nn] at htri
    linarith
  -- Combine P1 + P2 and apply exp(-·)
  have hsum : Filter.Tendsto (fun σ : ℝ => -(P1 σ + P2 σ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-g ω)) := by
    have := (hP1_tendsto.add hP2_tendsto).neg
    simpa using this
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hsum
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (hnorm_eq σ hσ).symm

/-- Continuity of the water-filling optimizer `waterFillAtten W lam` at every
continuity point `ω > 0` of `W` (including zeros `W ω = 0`, where `waterFillAtten W lam`
vanishes identically on a neighborhood of `ω`). -/
public theorem waterFillAtten_continuousAt
    (W : ℝ → ℝ) (lam ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω)
    (hW_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ W u) (hW_cont : ContinuousAt W ω) :
    ContinuousAt (waterFillAtten W lam) ω := by
  have harg_cont : ContinuousAt (fun u : ℝ => u ^ 2 * W u / lam) ω :=
    ((continuousAt_id.pow 2).mul hW_cont).div_const lam
  by_cases hW0 : W ω = 0
  · have hval0 : ω ^ 2 * W ω / lam < 1 := by simp [hW0]
    have hev1 : ∀ᶠ u in nhds ω, u ^ 2 * W u / lam < 1 :=
      harg_cont.eventually (Iio_mem_nhds hval0)
    have hev2 : ∀ᶠ u in nhds ω, (0 : ℝ) < u := Ioi_mem_nhds hω
    have hev_eq : waterFillAtten W lam =ᶠ[nhds ω] fun _ => (0 : ℝ) := by
      filter_upwards [hev1, hev2] with u hu1 hu2
      unfold waterFillAtten
      have hnn : 0 ≤ u ^ 2 * W u / lam := div_nonneg (mul_nonneg (sq_nonneg u) (hW_nn u hu2)) (le_of_lt hlam)
      have hlog : Real.log (u ^ 2 * W u / lam) ≤ 0 := Real.log_nonpos hnn (le_of_lt hu1)
      rw [max_eq_left hlog, zero_div]
    exact continuousAt_const.congr hev_eq.symm
  · have hWpos : 0 < W ω := lt_of_le_of_ne (hW_nn ω hω) (Ne.symm hW0)
    have harg_ne : ω ^ 2 * W ω / lam ≠ 0 := by positivity
    unfold waterFillAtten
    exact (continuousAt_const.max (harg_cont.log harg_ne)).div_const 2

/-- Integrated reflected-energy attainment of the exact global variational infimum
via dominated convergence for every a.e.-continuous spectral weight `W`. -/
public theorem waterFill_energy_tendsto
    (W : ℝ → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hW_meas : Measurable W) (hW_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ W u)
    (hW_int : MeasureTheory.IntegrableOn W (Set.Ioi 0))
    (hgStar_meas : Measurable (waterFillAtten W lam))
    (hgStar_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ waterFillAtten W lam u)
    (hgStar_int : MeasureTheory.IntegrableOn (fun u => waterFillAtten W lam u / u ^ 2) (Set.Ioi 0))
    (hrStar_diff : DifferentiableOn ℂ (outerSchur (waterFillAtten W lam)) {s : ℂ | 0 < s.re})
    (hrStar_le : ∀ s : ℂ, 0 < s.re → ‖outerSchur (waterFillAtten W lam) s‖ ≤ 1)
    (hW_ae_cont : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))), ContinuousAt W u) :
    Filter.Tendsto
      (fun σ : ℝ => ∫ u in Set.Ioi (0 : ℝ),
        W u * ‖outerSchur (waterFillAtten W lam) ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ u in Set.Ioi (0 : ℝ), min (W u) (lam / u ^ 2))) := by
  let gStar := waterFillAtten W lam
  let rStar := outerSchur gStar
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := W) ?_ ?_ hW_int ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ0 : 0 < σ := hσ
    have hline_cont : Continuous (fun u : ℝ => rStar ((σ : ℂ) + (u : ℂ) * Complex.I)) := by
      have hmap_cont : Continuous (fun u : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) := by fun_prop
      exact hrStar_diff.continuousOn.comp_continuous hmap_cont (fun u => by simp [hσ0])
    have hmeas : Measurable (fun u : ℝ => W u * ‖rStar ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) :=
      hW_meas.mul ((hline_cont.norm.pow 2).measurable)
    exact hmeas.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ0 : 0 < σ := hσ
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hW_u : 0 ≤ W u := hW_nn u hu
    have hr_le : ‖rStar ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ 1 := hrStar_le _ (by simp [hσ0])
    have hr_sq : ‖rStar ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (rStar ((σ : ℂ) + (u : ℂ) * Complex.I))]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hW_u (sq_nonneg _))]
    exact mul_le_of_le_one_right hW_u hr_sq
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi, hW_ae_cont] with u hu hcont
    have hg_cont : ContinuousAt gStar u := waterFillAtten_continuousAt W lam u hlam hu hW_nn hcont
    have hmod := outerSchur_boundary_modulus_tendsto gStar hgStar_meas hgStar_nn hgStar_int u hu hg_cont
    have hsq := (hmod.pow 2).const_mul (W u)
    have hlim : W u * (Real.exp (-gStar u)) ^ 2 = min (W u) (lam / u ^ 2) := by
      rw [← Real.exp_nat_mul]
      have h2 : (2 : ℕ) * (-gStar u) = -(2 * gStar u) := by push_cast; ring
      rw [h2]
      exact t07_atten_eq_min W lam u (hW_nn u hu) hu hlam
    rwa [hlim] at hsq

end WaterFilling
