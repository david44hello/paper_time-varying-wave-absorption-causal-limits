-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CausalLimits.Core.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace CausalLimits

/-!
# Proof of T12 — Rational Carrier Waterbed Identity and Pumped Maxwell Slab
-/

-- Helper: √(√(1 + c² u²)) squeeze showing (1/(2u)) log(1 + c² u²) → 0 as u → +∞
private lemma t12_tendsto_log_div_atTop (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun u : ℝ => (1 / (2 * u)) * Real.log (1 + c ^ 2 * u ^ 2))
      Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto (fun u : ℝ => 2 * Real.sqrt (Real.sqrt 2 * c) / Real.sqrt u)
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
    have h1 : 1 ≤ 1 + c ^ 2 * u ^ 2 := by linarith [show 0 ≤ c ^ 2 * u ^ 2 by positivity]
    exact mul_nonneg (by positivity) (Real.log_nonneg h1)
  · filter_upwards [Filter.eventually_gt_atTop (max (1 / c) 0)] with u hu
    have hu0 : 0 < u := lt_of_le_of_lt (le_max_right _ _) hu
    have hcu : 1 < c * u := by
      have h1 : 1 / c < u := lt_of_le_of_lt (le_max_left _ _) hu
      rwa [div_lt_iff₀ hc, mul_comm] at h1
    set v : ℝ := Real.sqrt (Real.sqrt (1 + c ^ 2 * u ^ 2))
    have hv_pos : 0 < v := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hv4 : v ^ 4 = 1 + c ^ 2 * u ^ 2 := by
      have h1 : v ^ 2 = Real.sqrt (1 + c ^ 2 * u ^ 2) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have h2 : (v ^ 2) ^ 2 = 1 + c ^ 2 * u ^ 2 := by rw [h1, Real.sq_sqrt (by positivity)]
      linarith only [h2, show v ^ 4 = (v ^ 2) ^ 2 by ring]
    have hlog_le : Real.log (1 + c ^ 2 * u ^ 2) ≤ 4 * v := by
      rw [← hv4, Real.log_pow]
      have hlv := Real.log_le_sub_one_of_pos hv_pos
      push_cast; linarith only [hlv]
    have hle1 : 1 + c ^ 2 * u ^ 2 ≤ (Real.sqrt 2 * c * u) ^ 2 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hcu2 : 1 ≤ c ^ 2 * u ^ 2 := by nlinarith only [hcu]
      have hrhs : (Real.sqrt 2 * c * u) ^ 2 = 2 * (c ^ 2 * u ^ 2) := by
        rw [mul_pow, mul_pow, hsq2]; ring
      linarith only [hcu2, hrhs]
    have hsqrt1 : Real.sqrt (1 + c ^ 2 * u ^ 2) ≤ Real.sqrt 2 * c * u :=
      (Real.sqrt_le_sqrt hle1).trans (le_of_eq (Real.sqrt_sq (by positivity)))
    have hv_le : v ≤ Real.sqrt (Real.sqrt 2 * c) * Real.sqrt u := by
      calc v = Real.sqrt (Real.sqrt (1 + c ^ 2 * u ^ 2)) := rfl
        _ ≤ Real.sqrt (Real.sqrt 2 * c * u) := Real.sqrt_le_sqrt hsqrt1
        _ = Real.sqrt (Real.sqrt 2 * c) * Real.sqrt u := Real.sqrt_mul (by positivity) u
    have hsqu : Real.sqrt u / u = 1 / Real.sqrt u := by
      have hne : Real.sqrt u ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu0)
      field_simp [ne_of_gt hu0, hne]
      exact Real.sq_sqrt (le_of_lt hu0)
    calc (1 / (2 * u)) * Real.log (1 + c ^ 2 * u ^ 2)
        ≤ (1 / (2 * u)) * (4 * v) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ ≤ (1 / (2 * u)) * (4 * (Real.sqrt (Real.sqrt 2 * c) * Real.sqrt u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_le (by norm_num)) (by positivity)
      _ = 2 * Real.sqrt (Real.sqrt 2 * c) * (Real.sqrt u / u) := by ring
      _ = 2 * Real.sqrt (Real.sqrt 2 * c) * (1 / Real.sqrt u) := by rw [hsqu]
      _ = 2 * Real.sqrt (Real.sqrt 2 * c) / Real.sqrt u := by ring

-- Part 1: Real root factor integral + integrability
private lemma t12_real_root_integral_and_integrable (a : ℝ) (ha : a ≠ 0) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ => Real.log ‖(1 : ℂ) - Complex.I * (u : ℂ) / (a : ℂ)‖ / u ^ 2) (Set.Ioi 0) ∧
    (1 / Real.pi) *
      (∫ u in Set.Ioi (0 : ℝ),
        Real.log ‖(1 : ℂ) - Complex.I * (u : ℂ) / (a : ℂ)‖ / u ^ 2) = 1 / (2 * |a|) := by
  have habs : 0 < |a| := abs_pos.mpr ha
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hpt : ∀ u : ℝ,
      Real.log ‖(1 : ℂ) - Complex.I * (u : ℂ) / (a : ℂ)‖ / u ^ 2 =
        Real.log (1 + u ^ 2 / a ^ 2) / (2 * u ^ 2) := by
    intro u
    have hnorm : ‖(1 : ℂ) - Complex.I * (u : ℂ) / (a : ℂ)‖ = Real.sqrt (1 + u ^ 2 / a ^ 2) := by
      rw [Complex.norm_def]
      congr 1
      have hre : ((1 : ℂ) - Complex.I * (u : ℂ) / (a : ℂ)).re = 1 := by
        simp [Complex.div_ofReal_re]
      have him : ((1 : ℂ) - Complex.I * (u : ℂ) / (a : ℂ)).im = -(u / a) := by
        simp [Complex.div_ofReal_im]
      rw [Complex.normSq_apply, hre, him]
      ring
    rw [hnorm, Real.log_sqrt (by positivity)]
    ring
  simp_rw [hpt]
  let F : ℝ → ℝ := fun u =>
    -(1 / (2 * u)) * Real.log (1 + u ^ 2 / a ^ 2) + (1 / |a|) * Real.arctan (u / |a|)
  have hF0 : F 0 = 0 := by simp [F]
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (Real.log (1 + u ^ 2 / a ^ 2) / (2 * u ^ 2)) u := by
    intro u hu
    have hu0 : 0 < u := hu
    have harg : 0 < 1 + u ^ 2 / a ^ 2 := by positivity
    have hd_inv : HasDerivAt (fun x : ℝ => -(1 / (2 * x))) (1 / (2 * u ^ 2)) u := by
      have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
        simpa using (hasDerivAt_id u).const_mul 2
      have h2 := (h1.inv (by positivity : 2 * u ≠ 0)).neg
      convert h2 using 1
      · funext x; simp [one_div]
      · field_simp [ne_of_gt hu0]
    have hd_log : HasDerivAt (fun x : ℝ => Real.log (1 + x ^ 2 / a ^ 2))
        ((2 * u / a ^ 2) / (1 + u ^ 2 / a ^ 2)) u := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / a ^ 2) (2 * u / a ^ 2) u := by
        simpa using (hasDerivAt_pow 2 u).div_const (a ^ 2)
      exact (h1.const_add 1).log (ne_of_gt harg)
    have hd_atan : HasDerivAt (fun x : ℝ => (1 / |a|) * Real.arctan (x / |a|))
        ((1 / |a|) * (1 / (1 + (u / |a|) ^ 2) * (1 / |a|))) u := by
      have h1 : HasDerivAt (fun x : ℝ => x / |a|) (1 / |a|) u := by
        simpa using (hasDerivAt_id u).div_const |a|
      exact h1.arctan.const_mul (1 / |a|)
    convert (hd_inv.mul hd_log).add hd_atan using 1
    have hsqabs : |a| ^ 2 = a ^ 2 := sq_abs a
    have hden1 : 1 + (u / |a|) ^ 2 = 1 + u ^ 2 / a ^ 2 := by rw [div_pow, hsqabs]
    rw [hden1]
    field_simp [ne_of_gt hu0, ne_of_gt habs, ne_of_gt ha2, ne_of_gt harg]
    rw [hsqabs]; ring
  have hnn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.log (1 + u ^ 2 / a ^ 2) / (2 * u ^ 2) := by
    intro u hu
    have hu0 : 0 < u := hu
    have h1 : 1 ≤ 1 + u ^ 2 / a ^ 2 := by linarith [show 0 ≤ u ^ 2 / a ^ 2 by positivity]
    exact div_nonneg (Real.log_nonneg h1) (by positivity)
  have hcont0 : ContinuousWithinAt F (Set.Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hF0]
    have ht1 : Filter.Tendsto (fun u : ℝ => -(1 / (2 * u)) * Real.log (1 + u ^ 2 / a ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hlow : Filter.Tendsto (fun u : ℝ => -(u / (2 * a ^ 2)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : ContinuousAt (fun u : ℝ => -(u / (2 * a ^ 2))) 0 :=
          (continuousAt_id.div_const (2 * a ^ 2)).neg
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : 0 < u := hu
        have hlog : Real.log (1 + u ^ 2 / a ^ 2) ≤ u ^ 2 / a ^ 2 := by
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u ^ 2 / a ^ 2)
          linarith only [this]
        have hmul : (1 / (2 * u)) * Real.log (1 + u ^ 2 / a ^ 2) ≤ u / (2 * a ^ 2) := by
          calc (1 / (2 * u)) * Real.log (1 + u ^ 2 / a ^ 2)
              ≤ (1 / (2 * u)) * (u ^ 2 / a ^ 2) := mul_le_mul_of_nonneg_left hlog (by positivity)
            _ = u / (2 * a ^ 2) := by field_simp [ne_of_gt hu0, ne_of_gt ha2]
        linarith only [hmul]
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : 0 < u := hu
        have h1 : 1 ≤ 1 + u ^ 2 / a ^ 2 := by linarith [show 0 ≤ u ^ 2 / a ^ 2 by positivity]
        have hnn_log : 0 ≤ Real.log (1 + u ^ 2 / a ^ 2) := Real.log_nonneg h1
        have : 0 ≤ (1 / (2 * u)) * Real.log (1 + u ^ 2 / a ^ 2) := mul_nonneg (by positivity) hnn_log
        linarith only [this]
    have ht2 : Filter.Tendsto (fun u : ℝ => (1 / |a|) * Real.arctan (u / |a|))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : ContinuousAt (fun u : ℝ => (1 / |a|) * Real.arctan (u / |a|)) 0 :=
        continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp (continuousAt_id.div_const |a|))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa [F] using ht1.add ht2
  have hinf : Filter.Tendsto F Filter.atTop (nhds (Real.pi / (2 * |a|))) := by
    have ht1 : Filter.Tendsto (fun u : ℝ => -(1 / (2 * u)) * Real.log (1 + u ^ 2 / a ^ 2))
        Filter.atTop (nhds 0) := by
      have h0 := (t12_tendsto_log_div_atTop (1 / |a|) (by positivity)).neg
      simp only [neg_zero] at h0
      refine h0.congr fun u => ?_
      have hsq : (1 / |a|) ^ 2 * u ^ 2 = u ^ 2 / a ^ 2 := by rw [div_pow, one_pow, sq_abs]; ring
      rw [hsq]; ring
    have ht2 : Filter.Tendsto (fun u : ℝ => (1 / |a|) * Real.arctan (u / |a|))
        Filter.atTop (nhds (Real.pi / (2 * |a|))) := by
      have hdiv : Filter.Tendsto (fun u : ℝ => u / |a|) Filter.atTop Filter.atTop := by
        simpa [div_eq_mul_inv] using Filter.tendsto_id.atTop_mul_const (inv_pos.mpr habs)
      have hatan : Filter.Tendsto (fun u : ℝ => Real.arctan (u / |a|)) Filter.atTop (nhds (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
      convert hatan.const_mul (1 / |a|) using 1
      congr 1; ring
    simpa [F] using ht1.add ht2
  have hint : MeasureTheory.IntegrableOn (fun u : ℝ => Real.log (1 + u ^ 2 / a ^ 2) / (2 * u ^ 2)) (Set.Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont0 hderiv hnn hinf
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcont0 hderiv hnn hinf
  rw [hF0, sub_zero] at hval
  refine ⟨hint, ?_⟩
  rw [hval]
  field_simp [ne_of_gt Real.pi_pos, ne_of_gt habs]

-- Helper: integral of 1 / (1 + u^2) on Ioi 0 is π / 2
private lemma t12_inv_one_add_sq_Ioi :
    MeasureTheory.IntegrableOn (fun u : ℝ => 1 / (1 + u ^ 2)) (Set.Ioi 0) ∧
    (∫ u in Set.Ioi (0 : ℝ), 1 / (1 + u ^ 2)) = Real.pi / 2 := by
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt Real.arctan (1 / (1 + u ^ 2)) u := by
    intro u _
    simpa [one_div] using Real.hasDerivAt_arctan u
  have hnn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ 1 / (1 + u ^ 2) := fun u _ => by positivity
  have hinf : Filter.Tendsto Real.arctan Filter.atTop (nhds (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hint := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hinf
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hinf
  simp only [Real.arctan_zero, sub_zero] at hval
  exact ⟨hint, hval⟩

-- Part 2: Complex conjugate pair integral + integrability
private lemma t12_conj_pair_integral_and_integrable (a : ℂ) (ha : a.re ≠ 0) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ =>
        Real.log ‖((1 : ℂ) - Complex.I * (u : ℂ) / a) *
          ((1 : ℂ) - Complex.I * (u : ℂ) / starRingEnd ℂ a)‖ / u ^ 2) (Set.Ioi 0) ∧
    (1 / Real.pi) *
      (∫ u in Set.Ioi (0 : ℝ),
        Real.log ‖((1 : ℂ) - Complex.I * (u : ℂ) / a) *
          ((1 : ℂ) - Complex.I * (u : ℂ) / starRingEnd ℂ a)‖ / u ^ 2) = |(a⁻¹).re| := by
  have ha_ne : a ≠ 0 := by intro h0; rw [h0] at ha; simp at ha
  set p : ℝ := (a⁻¹).re
  set q : ℝ := -(a⁻¹).im
  have hp_ne : p ≠ 0 := by
    dsimp only [p]
    rw [Complex.inv_re]
    exact div_ne_zero ha (ne_of_gt (Complex.normSq_pos.mpr ha_ne))
  have hp_abs : 0 < |p| := abs_pos.mpr hp_ne
  have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp_ne
  set r2 : ℝ := p ^ 2 + q ^ 2
  have hr2 : 0 < r2 := by dsimp only [r2]; positivity
  let Ap : ℝ → ℝ := fun u => 1 + 2 * q * u + r2 * u ^ 2
  let Am : ℝ → ℝ := fun u => 1 - 2 * q * u + r2 * u ^ 2
  have hAp_lb : ∀ u : ℝ, p ^ 2 / r2 ≤ Ap u := by
    intro u
    have hcomp : r2 * Ap u = (r2 * u + q) ^ 2 + p ^ 2 := by dsimp only [Ap, r2]; ring
    rw [div_le_iff₀ hr2, mul_comm, hcomp]
    linarith only [sq_nonneg (r2 * u + q)]
  have hAm_lb : ∀ u : ℝ, p ^ 2 / r2 ≤ Am u := by
    intro u
    have hcomp : r2 * Am u = (r2 * u - q) ^ 2 + p ^ 2 := by dsimp only [Am, r2]; ring
    rw [div_le_iff₀ hr2, mul_comm, hcomp]
    linarith only [sq_nonneg (r2 * u - q)]
  have hAp_pos : ∀ u : ℝ, 0 < Ap u := fun u => lt_of_lt_of_le (by positivity) (hAp_lb u)
  have hAm_pos : ∀ u : ℝ, 0 < Am u := fun u => lt_of_lt_of_le (by positivity) (hAm_lb u)
  have hpt : ∀ u : ℝ,
      Real.log ‖((1 : ℂ) - Complex.I * (u : ℂ) / a) *
          ((1 : ℂ) - Complex.I * (u : ℂ) / starRingEnd ℂ a)‖ / u ^ 2 =
        Real.log (Ap u * Am u) / (2 * u ^ 2) := by
    intro u
    have hnorm1 : ‖(1 : ℂ) - Complex.I * (u : ℂ) / a‖ ^ 2 = Am u := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hdiv : (Complex.I * (u : ℂ) / a) = Complex.I * (u : ℂ) * a⁻¹ := by rw [div_eq_mul_inv]
      rw [hdiv]
      have hre : ((1 : ℂ) - Complex.I * (u : ℂ) * a⁻¹).re = 1 - q * u := by
        simp [q]; ring
      have him : ((1 : ℂ) - Complex.I * (u : ℂ) * a⁻¹).im = -(p * u) := by
        simp [p]; ring
      rw [hre, him]; dsimp only [Am, r2]; ring
    have hnorm2 : ‖(1 : ℂ) - Complex.I * (u : ℂ) / starRingEnd ℂ a‖ ^ 2 = Ap u := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hdiv : (Complex.I * (u : ℂ) / starRingEnd ℂ a) =
          Complex.I * (u : ℂ) * starRingEnd ℂ (a⁻¹) := by
        rw [div_eq_mul_inv, map_inv₀]
      rw [hdiv]
      have hre : ((1 : ℂ) - Complex.I * (u : ℂ) * starRingEnd ℂ (a⁻¹)).re = 1 + q * u := by
        simp [q]; ring
      have him : ((1 : ℂ) - Complex.I * (u : ℂ) * starRingEnd ℂ (a⁻¹)).im = -(p * u) := by
        simp [p]; ring
      rw [hre, him]; dsimp only [Ap, r2]; ring
    have hprod_norm : ‖((1 : ℂ) - Complex.I * (u : ℂ) / a) *
        ((1 : ℂ) - Complex.I * (u : ℂ) / starRingEnd ℂ a)‖ = Real.sqrt (Ap u * Am u) := by
      rw [norm_mul]
      have hn1 : ‖(1 : ℂ) - Complex.I * (u : ℂ) / a‖ = Real.sqrt (Am u) := by
        rw [← hnorm1, Real.sqrt_sq (norm_nonneg _)]
      have hn2 : ‖(1 : ℂ) - Complex.I * (u : ℂ) / starRingEnd ℂ a‖ = Real.sqrt (Ap u) := by
        rw [← hnorm2, Real.sqrt_sq (norm_nonneg _)]
      rw [hn1, hn2, ← Real.sqrt_mul (le_of_lt (hAm_pos u)), mul_comm]
    rw [hprod_norm, Real.log_sqrt (mul_nonneg (le_of_lt (hAp_pos u)) (le_of_lt (hAm_pos u)))]
    ring
  simp_rw [hpt]
  -- Lower bound on Real.log (Ap u * Am u) / (2 * u^2) ≥ -C / (1 + u^2)
  set m : ℝ := (p ^ 2 / r2) ^ 2
  have hm_pos : 0 < m := by positivity
  have hm_le : ∀ u : ℝ, m ≤ Ap u * Am u := fun u => by
    dsimp only [m]; rw [sq]
    exact mul_le_mul (hAp_lb u) (hAm_lb u) (by positivity) (le_of_lt (hAp_pos u))
  have hprod_expand : ∀ u : ℝ,
      Ap u * Am u - 1 = (2 * (p ^ 2 - q ^ 2) + r2 ^ 2 * u ^ 2) * u ^ 2 := fun u => by
    dsimp only [Ap, Am, r2]; ring
  set C : ℝ := max (2 * (|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) / m) (|Real.log m| + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : 0 < |Real.log m| + 1) (le_max_right _ _)
  have hshift_nn : ∀ u ∈ Set.Ioi (0 : ℝ),
      0 ≤ Real.log (Ap u * Am u) / (2 * u ^ 2) + C / (1 + u ^ 2) := by
    intro u hu
    have hu0 : 0 < u := hu
    have hprod_pos : 0 < Ap u * Am u := mul_pos (hAp_pos u) (hAm_pos u)
    by_cases hu1 : u ≤ 1
    · have hlog_lb : -(|Ap u * Am u - 1| / m) ≤ Real.log (Ap u * Am u) := by
        have h1 : Real.log ((Ap u * Am u)⁻¹) ≤ (Ap u * Am u)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr hprod_pos)
        rw [Real.log_inv] at h1
        have h2 : (Ap u * Am u)⁻¹ - 1 = (1 - Ap u * Am u) / (Ap u * Am u) := by
          rw [inv_eq_one_div, sub_div, div_self (ne_of_gt hprod_pos)]
        have h3 : (1 - Ap u * Am u) / (Ap u * Am u) ≤ |Ap u * Am u - 1| / m := by
          have hnum : 1 - Ap u * Am u ≤ |Ap u * Am u - 1| := by
            rw [← abs_neg, neg_sub]; exact le_abs_self _
          calc (1 - Ap u * Am u) / (Ap u * Am u)
              ≤ |Ap u * Am u - 1| / (Ap u * Am u) := div_le_div_of_nonneg_right hnum (le_of_lt hprod_pos)
            _ ≤ |Ap u * Am u - 1| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm_pos (hm_le u)
        linarith only [h1, h2, h3]
      have habs_le : |Ap u * Am u - 1| ≤ (|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) * u ^ 2 := by
        rw [hprod_expand, abs_mul, abs_of_nonneg (sq_nonneg u)]
        have htri : |2 * (p ^ 2 - q ^ 2) + r2 ^ 2 * u ^ 2| ≤ |2 * (p ^ 2 - q ^ 2)| + r2 ^ 2 := by
          have h1 := abs_add_le (2 * (p ^ 2 - q ^ 2)) (r2 ^ 2 * u ^ 2)
          rw [abs_of_nonneg (by positivity : 0 ≤ r2 ^ 2 * u ^ 2)] at h1
          have hu2 : u ^ 2 ≤ 1 := by nlinarith only [hu0, hu1]
          have h2 : r2 ^ 2 * u ^ 2 ≤ r2 ^ 2 := mul_le_of_le_one_right (sq_nonneg r2) hu2
          linarith only [h1, h2]
        exact mul_le_mul_of_nonneg_right htri (sq_nonneg u)
      have hdiv_lb : -((|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) / (2 * m)) ≤
          Real.log (Ap u * Am u) / (2 * u ^ 2) := by
        have h1 : -(|Ap u * Am u - 1| / m) / (2 * u ^ 2) ≤ Real.log (Ap u * Am u) / (2 * u ^ 2) :=
          div_le_div_of_nonneg_right hlog_lb (by positivity)
        have h2 : |Ap u * Am u - 1| / m / (2 * u ^ 2) ≤ (|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) / (2 * m) := by
          have h3 := div_le_div_of_nonneg_right habs_le (le_of_lt hm_pos)
          have h4 := div_le_div_of_nonneg_right h3 (by positivity : 0 ≤ 2 * u ^ 2)
          have h5 : (|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) * u ^ 2 / m / (2 * u ^ 2) =
              (|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) / (2 * m) := by
            field_simp [ne_of_gt hu0, ne_of_gt hm_pos]
          linarith only [h4, h5]
        have hneg : -(|Ap u * Am u - 1| / m) / (2 * u ^ 2) = -(|Ap u * Am u - 1| / m / (2 * u ^ 2)) :=
          neg_div _ _
        linarith only [h1, h2, hneg]
      have hC_ge : (|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) / (2 * m) ≤ C / (1 + u ^ 2) := by
        have h1u2 : 1 + u ^ 2 ≤ 2 := by nlinarith only [hu0, hu1]
        have hC1 : 2 * (|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) / m ≤ C := le_max_left _ _
        have hhalf : (|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) / (2 * m) ≤
            (2 * (|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) / m) / 2 := by
          have hnn : 0 ≤ (|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) / m := by positivity
          have heq1 : (|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) / (2 * m) =
              ((|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) / m) / 2 := by ring
          have heq2 : (2 * (|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) / m) / 2 =
              (|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) / m := by ring
          linarith only [hnn, heq1, heq2]
        calc (|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) / (2 * m)
            ≤ (2 * (|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) / m) / 2 := hhalf
          _ ≤ C / 2 := div_le_div_of_nonneg_right hC1 (by norm_num)
          _ ≤ C / (1 + u ^ 2) := div_le_div_of_nonneg_left (le_of_lt hC_pos) (by positivity) h1u2
      linarith only [hdiv_lb, hC_ge]
    · push Not at hu1
      have hlog_ge : -|Real.log m| ≤ Real.log (Ap u * Am u) := by
        have h1 : Real.log m ≤ Real.log (Ap u * Am u) := Real.log_le_log hm_pos (hm_le u)
        linarith only [h1, neg_abs_le (Real.log m)]
      have h1u2 : 1 + u ^ 2 ≤ 2 * u ^ 2 := by nlinarith only [hu1]
      have hC2 : |Real.log m| ≤ C := le_trans (by linarith) (le_max_right _ _)
      have hterm : |Real.log m| / (2 * u ^ 2) ≤ C / (1 + u ^ 2) := by
        calc |Real.log m| / (2 * u ^ 2)
            ≤ C / (2 * u ^ 2) := div_le_div_of_nonneg_right hC2 (by positivity)
          _ ≤ C / (1 + u ^ 2) := div_le_div_of_nonneg_left (le_of_lt hC_pos) (by positivity) h1u2
      have hdiv : -|Real.log m| / (2 * u ^ 2) ≤ Real.log (Ap u * Am u) / (2 * u ^ 2) :=
        div_le_div_of_nonneg_right hlog_ge (by positivity)
      have hneg : -|Real.log m| / (2 * u ^ 2) = -(|Real.log m| / (2 * u ^ 2)) := neg_div _ _
      linarith only [hdiv, hterm, hneg]
  -- Exact antiderivative F of Real.log (Ap u * Am u) / (2 * u^2)
  let F : ℝ → ℝ := fun u =>
    -(1 / (2 * u)) * Real.log (Ap u * Am u) - (q / 2) * Real.log (Ap u / Am u) +
      |p| * (Real.arctan ((q + r2 * u) / |p|) + Real.arctan ((-q + r2 * u) / |p|))
  have hF0 : F 0 = 0 := by
    simp [F, Ap, Am, neg_div, Real.arctan_neg]
  have hF_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (Real.log (Ap u * Am u) / (2 * u ^ 2)) u := by
    intro u hu
    have hu0 : 0 < u := hu
    have hAp_d : HasDerivAt Ap (2 * q + 2 * r2 * u) u := by
      have h1 : HasDerivAt (fun x : ℝ => 2 * q * x) (2 * q) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * q)
      have h2 : HasDerivAt (fun x : ℝ => r2 * x ^ 2) (r2 * (2 * u)) u := by
        simpa using (hasDerivAt_pow 2 u).const_mul r2
      convert (h1.const_add 1).add h2 using 1; ring
    have hAm_d : HasDerivAt Am (-(2 * q) + 2 * r2 * u) u := by
      have h1 : HasDerivAt (fun x : ℝ => 2 * q * x) (2 * q) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * q)
      have h2 : HasDerivAt (fun x : ℝ => r2 * x ^ 2) (r2 * (2 * u)) u := by
        simpa using (hasDerivAt_pow 2 u).const_mul r2
      convert (h1.const_sub 1).add h2 using 1; ring
    have hd_inv : HasDerivAt (fun x : ℝ => -(1 / (2 * x))) (1 / (2 * u ^ 2)) u := by
      have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
        simpa using (hasDerivAt_id u).const_mul 2
      have h2 := (h1.inv (by positivity : 2 * u ≠ 0)).neg
      convert h2 using 1
      · funext x; simp [one_div]
      · field_simp [ne_of_gt hu0]
    have hd_log_prod : HasDerivAt (fun x : ℝ => Real.log (Ap x * Am x))
        ((2 * q + 2 * r2 * u) / Ap u + (-(2 * q) + 2 * r2 * u) / Am u) u := by
      have h1 := (hAp_d.mul hAm_d).log (ne_of_gt (mul_pos (hAp_pos u) (hAm_pos u)))
      convert h1 using 1
      simp only [Pi.mul_apply]
      field_simp [ne_of_gt (hAp_pos u), ne_of_gt (hAm_pos u)]
    have hd_log_div : HasDerivAt (fun x : ℝ => (q / 2) * Real.log (Ap x / Am x))
        ((q / 2) * ((2 * q + 2 * r2 * u) / Ap u - (-(2 * q) + 2 * r2 * u) / Am u)) u := by
      have h1 := (hAp_d.div hAm_d (ne_of_gt (hAm_pos u))).log
        (ne_of_gt (div_pos (hAp_pos u) (hAm_pos u)))
      convert h1.const_mul (q / 2) using 1
      simp only [Pi.div_apply]
      field_simp [ne_of_gt (hAp_pos u), ne_of_gt (hAm_pos u)]
    have hd_atan1 : HasDerivAt (fun x : ℝ => Real.arctan ((q + r2 * x) / |p|))
        ((p ^ 2 / |p|) / Ap u) u := by
      have hlin : HasDerivAt (fun x : ℝ => (q + r2 * x) / |p|) (r2 / |p|) u := by
        have h1 : HasDerivAt (fun x : ℝ => r2 * x) r2 u := by
          simpa using (hasDerivAt_id u).const_mul r2
        simpa using (h1.const_add q).div_const |p|
      convert hlin.arctan using 1
      have hden : 1 + ((q + r2 * u) / |p|) ^ 2 = r2 * Ap u / p ^ 2 := by
        rw [div_pow, sq_abs]; field_simp [ne_of_gt hp2]; dsimp only [Ap, r2]; ring
      rw [hden]
      field_simp [ne_of_gt hp_abs, ne_of_gt hr2, ne_of_gt (hAp_pos u), ne_of_gt hp2]
    have hd_atan2 : HasDerivAt (fun x : ℝ => Real.arctan ((-q + r2 * x) / |p|))
        ((p ^ 2 / |p|) / Am u) u := by
      have hlin : HasDerivAt (fun x : ℝ => (-q + r2 * x) / |p|) (r2 / |p|) u := by
        have h1 : HasDerivAt (fun x : ℝ => r2 * x) r2 u := by
          simpa using (hasDerivAt_id u).const_mul r2
        simpa using (h1.const_add (-q)).div_const |p|
      convert hlin.arctan using 1
      have hden : 1 + ((-q + r2 * u) / |p|) ^ 2 = r2 * Am u / p ^ 2 := by
        rw [div_pow, sq_abs]; field_simp [ne_of_gt hp2]; dsimp only [Am, r2]; ring
      rw [hden]
      field_simp [ne_of_gt hp_abs, ne_of_gt hr2, ne_of_gt (hAm_pos u), ne_of_gt hp2]
    have hd_atan := (hd_atan1.add hd_atan2).const_mul |p|
    convert ((hd_inv.mul hd_log_prod).sub hd_log_div).add hd_atan using 1
    field_simp [ne_of_gt hu0, ne_of_gt (hAp_pos u), ne_of_gt (hAm_pos u), ne_of_gt hp_abs]
    dsimp only [Ap, Am, r2]
    ring
  have hF_cont0 : ContinuousWithinAt F (Set.Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hF0]
    have ht1 : Filter.Tendsto (fun u : ℝ => -(1 / (2 * u)) * Real.log (Ap u * Am u))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      set B : ℝ := (|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) / (2 * m)
      have hlow : Filter.Tendsto (fun u : ℝ => -(B * u)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : ContinuousAt (fun u : ℝ => -(B * u)) 0 := (continuousAt_const.mul continuousAt_id).neg
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hhigh : Filter.Tendsto (fun u : ℝ => B * u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : ContinuousAt (fun u : ℝ => B * u) 0 := continuousAt_const.mul continuousAt_id
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
        have hu0 : 0 < u := hu.1
        have hu1 : u ≤ 1 := le_of_lt hu.2
        have hprod_pos : 0 < Ap u * Am u := mul_pos (hAp_pos u) (hAm_pos u)
        have hlog_ub : Real.log (Ap u * Am u) ≤ |Ap u * Am u - 1| / m := by
          have h1 : Real.log (Ap u * Am u) ≤ Ap u * Am u - 1 := Real.log_le_sub_one_of_pos hprod_pos
          have hm1 : m ≤ 1 := by
            have h0 : m ≤ Ap 0 * Am 0 := hm_le 0
            simp only [Ap, Am, mul_zero, add_zero, sub_zero, zero_pow two_ne_zero, mul_one] at h0
            exact h0
          have h2 : |Ap u * Am u - 1| ≤ |Ap u * Am u - 1| / m := by
            rw [le_div_iff₀ hm_pos]; nlinarith only [hm1, abs_nonneg (Ap u * Am u - 1)]
          linarith only [h1, le_abs_self (Ap u * Am u - 1), h2]
        have habs_le : |Ap u * Am u - 1| ≤ (|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) * u ^ 2 := by
          rw [hprod_expand, abs_mul, abs_of_nonneg (sq_nonneg u)]
          have htri := abs_add_le (2 * (p ^ 2 - q ^ 2)) (r2 ^ 2 * u ^ 2)
          rw [abs_of_nonneg (by positivity : 0 ≤ r2 ^ 2 * u ^ 2)] at htri
          have hu2 : u ^ 2 ≤ 1 := by nlinarith only [hu0, hu1]
          have h2 : r2 ^ 2 * u ^ 2 ≤ r2 ^ 2 := mul_le_of_le_one_right (sq_nonneg r2) hu2
          exact mul_le_mul_of_nonneg_right (by linarith only [htri, h2]) (sq_nonneg u)
        have hmul : (1 / (2 * u)) * Real.log (Ap u * Am u) ≤ B * u := by
          calc (1 / (2 * u)) * Real.log (Ap u * Am u)
              ≤ (1 / (2 * u)) * (|Ap u * Am u - 1| / m) := mul_le_mul_of_nonneg_left hlog_ub (by positivity)
            _ ≤ (1 / (2 * u)) * (((|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) * u ^ 2) / m) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right habs_le (le_of_lt hm_pos)) (by positivity)
            _ = B * u := by dsimp only [B]; field_simp [ne_of_gt hu0, ne_of_gt hm_pos]
        linarith only [hmul]
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
        have hu0 : 0 < u := hu.1
        have hu1 : u ≤ 1 := le_of_lt hu.2
        have hprod_pos : 0 < Ap u * Am u := mul_pos (hAp_pos u) (hAm_pos u)
        have hlog_lb : -(|Ap u * Am u - 1| / m) ≤ Real.log (Ap u * Am u) := by
          have h1 : Real.log ((Ap u * Am u)⁻¹) ≤ (Ap u * Am u)⁻¹ - 1 :=
            Real.log_le_sub_one_of_pos (inv_pos.mpr hprod_pos)
          rw [Real.log_inv] at h1
          have h2 : (Ap u * Am u)⁻¹ - 1 = (1 - Ap u * Am u) / (Ap u * Am u) := by
            rw [inv_eq_one_div, sub_div, div_self (ne_of_gt hprod_pos)]
          have h3 : (1 - Ap u * Am u) / (Ap u * Am u) ≤ |Ap u * Am u - 1| / m := by
            have hnum : 1 - Ap u * Am u ≤ |Ap u * Am u - 1| := by
              rw [← abs_neg, neg_sub]; exact le_abs_self _
            calc (1 - Ap u * Am u) / (Ap u * Am u)
                ≤ |Ap u * Am u - 1| / (Ap u * Am u) := div_le_div_of_nonneg_right hnum (le_of_lt hprod_pos)
              _ ≤ |Ap u * Am u - 1| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm_pos (hm_le u)
          linarith only [h1, h2, h3]
        have habs_le : |Ap u * Am u - 1| ≤ (|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) * u ^ 2 := by
          rw [hprod_expand, abs_mul, abs_of_nonneg (sq_nonneg u)]
          have htri := abs_add_le (2 * (p ^ 2 - q ^ 2)) (r2 ^ 2 * u ^ 2)
          rw [abs_of_nonneg (by positivity : 0 ≤ r2 ^ 2 * u ^ 2)] at htri
          have hu2 : u ^ 2 ≤ 1 := by nlinarith only [hu0, hu1]
          have h2 : r2 ^ 2 * u ^ 2 ≤ r2 ^ 2 := mul_le_of_le_one_right (sq_nonneg r2) hu2
          exact mul_le_mul_of_nonneg_right (by linarith only [htri, h2]) (sq_nonneg u)
        have hmul : -(1 / (2 * u)) * Real.log (Ap u * Am u) ≤ B * u := by
          have hneg : -Real.log (Ap u * Am u) ≤ |Ap u * Am u - 1| / m := by linarith only [hlog_lb]
          calc -(1 / (2 * u)) * Real.log (Ap u * Am u)
              = (1 / (2 * u)) * (-Real.log (Ap u * Am u)) := by ring
            _ ≤ (1 / (2 * u)) * (|Ap u * Am u - 1| / m) := mul_le_mul_of_nonneg_left hneg (by positivity)
            _ ≤ (1 / (2 * u)) * (((|2 * (p ^ 2 - q ^ 2)| + r2 ^ 2) * u ^ 2) / m) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right habs_le (le_of_lt hm_pos)) (by positivity)
            _ = B * u := by dsimp only [B]; field_simp [ne_of_gt hu0, ne_of_gt hm_pos]
        exact hmul
    have ht2 : Filter.Tendsto (fun u : ℝ => (q / 2) * Real.log (Ap u / Am u))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : ContinuousAt (fun u : ℝ => (q / 2) * Real.log (Ap u / Am u)) 0 := by
        have hAp_c : ContinuousAt Ap 0 := by unfold Ap; fun_prop
        have hAm_c : ContinuousAt Am 0 := by unfold Am; fun_prop
        have hdiv_c : ContinuousAt (fun u : ℝ => Ap u / Am u) 0 := hAp_c.div hAm_c (ne_of_gt (hAm_pos 0))
        have hlog_c : ContinuousAt (fun u : ℝ => Real.log (Ap u / Am u)) 0 :=
          ContinuousAt.comp (g := Real.log) (Real.continuousAt_log (ne_of_gt (div_pos (hAp_pos 0) (hAm_pos 0)))) hdiv_c
        exact continuousAt_const.mul hlog_c
      have hval : (q / 2) * Real.log (Ap 0 / Am 0) = 0 := by simp [Ap, Am]
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [hval] at ht
    have ht3 : Filter.Tendsto (fun u : ℝ =>
        |p| * (Real.arctan ((q + r2 * u) / |p|) + Real.arctan ((-q + r2 * u) / |p|)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : ContinuousAt (fun u : ℝ =>
          |p| * (Real.arctan ((q + r2 * u) / |p|) + Real.arctan ((-q + r2 * u) / |p|))) 0 := by
        fun_prop
      have hval : |p| * (Real.arctan ((q + r2 * 0) / |p|) + Real.arctan ((-q + r2 * 0) / |p|)) = 0 := by
        simp [neg_div, Real.arctan_neg]
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [hval] at ht
    simpa [F] using (ht1.sub ht2).add ht3
  have hF_inf : Filter.Tendsto F Filter.atTop (nhds (Real.pi * |p|)) := by
    have ht1 : Filter.Tendsto (fun u : ℝ => -(1 / (2 * u)) * Real.log (Ap u * Am u))
        Filter.atTop (nhds 0) := by
      have hlow : Filter.Tendsto (fun u : ℝ => -((1 / u) * Real.log (1 + r2 * u ^ 2)))
          Filter.atTop (nhds 0) := by
        have h0 := (t12_tendsto_log_div_atTop (Real.sqrt r2) (Real.sqrt_pos.mpr hr2)).const_mul (-2)
        simp only [mul_zero] at h0
        refine h0.congr fun u => ?_
        rw [Real.sq_sqrt (le_of_lt hr2)]; ring
      have hhigh : Filter.Tendsto (fun u : ℝ => |Real.log m| / (2 * u))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Filter.tendsto_id.const_mul_atTop two_pos)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
        have hprod_le : Ap u * Am u ≤ (1 + r2 * u ^ 2) ^ 2 := by
          have heq : Ap u * Am u = (1 + r2 * u ^ 2) ^ 2 - 4 * q ^ 2 * u ^ 2 := by
            dsimp only [Ap, Am]; ring
          linarith only [heq, show 0 ≤ 4 * q ^ 2 * u ^ 2 by positivity]
        have hlog_le : Real.log (Ap u * Am u) ≤ 2 * Real.log (1 + r2 * u ^ 2) := by
          have h1 := Real.log_le_log (mul_pos (hAp_pos u) (hAm_pos u)) hprod_le
          rw [Real.log_pow] at h1; push_cast at h1; exact h1
        have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 1 / (2 * u))
        linarith only [hmul, show (1 / (2 * u)) * (2 * Real.log (1 + r2 * u ^ 2)) =
          (1 / u) * Real.log (1 + r2 * u ^ 2) by ring]
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
        have hlog_ge : -|Real.log m| ≤ Real.log (Ap u * Am u) := by
          have h1 := Real.log_le_log hm_pos (hm_le u)
          linarith only [h1, neg_abs_le (Real.log m)]
        have hneg : -Real.log (Ap u * Am u) ≤ |Real.log m| := by linarith only [hlog_ge]
        calc -(1 / (2 * u)) * Real.log (Ap u * Am u)
            = (1 / (2 * u)) * (-Real.log (Ap u * Am u)) := by ring
          _ ≤ (1 / (2 * u)) * |Real.log m| := mul_le_mul_of_nonneg_left hneg (by positivity)
          _ = |Real.log m| / (2 * u) := by ring
    have ht2 : Filter.Tendsto (fun u : ℝ => (q / 2) * Real.log (Ap u / Am u))
        Filter.atTop (nhds 0) := by
      have hrat : Filter.Tendsto (fun u : ℝ => Ap u / Am u) Filter.atTop (nhds 1) := by
        have hnum : Filter.Tendsto (fun u : ℝ => 1 / u ^ 2 + 2 * q / u + r2)
            Filter.atTop (nhds r2) := by
          have h1 : Filter.Tendsto (fun u : ℝ => 1 / u ^ 2) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop two_ne_zero)
          have h2 : Filter.Tendsto (fun u : ℝ => 2 * q / u) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop Filter.tendsto_id
          simpa using (h1.add h2).add tendsto_const_nhds
        have hden : Filter.Tendsto (fun u : ℝ => 1 / u ^ 2 - 2 * q / u + r2)
            Filter.atTop (nhds r2) := by
          have h1 : Filter.Tendsto (fun u : ℝ => 1 / u ^ 2) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop two_ne_zero)
          have h2 : Filter.Tendsto (fun u : ℝ => 2 * q / u) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop Filter.tendsto_id
          simpa using (h1.sub h2).add tendsto_const_nhds
        have hdiv := hnum.div hden (ne_of_gt hr2)
        rw [div_self (ne_of_gt hr2)] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
        simp only [Pi.div_apply]
        dsimp only [Ap, Am]
        field_simp [ne_of_gt hu]
      have hlog : Filter.Tendsto (fun u : ℝ => Real.log (Ap u / Am u)) Filter.atTop (nhds 0) := by
        have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
        rw [Real.log_one] at hcomp
        exact hcomp
      simpa using hlog.const_mul (q / 2)
    have ht3 : Filter.Tendsto (fun u : ℝ =>
        |p| * (Real.arctan ((q + r2 * u) / |p|) + Real.arctan ((-q + r2 * u) / |p|)))
        Filter.atTop (nhds (Real.pi * |p|)) := by
      have ha1 : Filter.Tendsto (fun u : ℝ => (q + r2 * u) / |p|) Filter.atTop Filter.atTop := by
        have h1 : Filter.Tendsto (fun u : ℝ => q + r2 * u) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_left _ q (Filter.tendsto_id.const_mul_atTop hr2)
        simpa [div_eq_mul_inv] using h1.atTop_mul_const (inv_pos.mpr hp_abs)
      have ha2 : Filter.Tendsto (fun u : ℝ => (-q + r2 * u) / |p|) Filter.atTop Filter.atTop := by
        have h1 : Filter.Tendsto (fun u : ℝ => -q + r2 * u) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_left _ (-q) (Filter.tendsto_id.const_mul_atTop hr2)
        simpa [div_eq_mul_inv] using h1.atTop_mul_const (inv_pos.mpr hp_abs)
      have htA : Filter.Tendsto (fun u : ℝ => Real.arctan ((q + r2 * u) / |p|))
          Filter.atTop (nhds (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ha1
      have htB : Filter.Tendsto (fun u : ℝ => Real.arctan ((-q + r2 * u) / |p|))
          Filter.atTop (nhds (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ha2
      convert (htA.add htB).const_mul |p| using 1
      congr 1; ring
    simpa [F] using (ht1.sub ht2).add ht3
  -- Apply shifted nonneg improper FTC to G(u) = F(u) + C * arctan u
  let G : ℝ → ℝ := fun u => F u + C * Real.arctan u
  have hG0 : G 0 = 0 := by simp [G, hF0]
  have hG_cont0 : ContinuousWithinAt G (Set.Ici 0) 0 :=
    hF_cont0.add (continuous_const.mul Real.continuous_arctan).continuousWithinAt
  have hG_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt G (Real.log (Ap u * Am u) / (2 * u ^ 2) + C / (1 + u ^ 2)) u := by
    intro u hu
    have ha_d : HasDerivAt (fun x : ℝ => C * Real.arctan x) (C / (1 + u ^ 2)) u := by
      convert (Real.hasDerivAt_arctan u).const_mul C using 1; ring
    exact (hF_deriv u hu).add ha_d
  have hG_inf : Filter.Tendsto G Filter.atTop (nhds (Real.pi * |p| + C * (Real.pi / 2))) :=
    hF_inf.add ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul C)
  have hG_int : MeasureTheory.IntegrableOn
      (fun u : ℝ => Real.log (Ap u * Am u) / (2 * u ^ 2) + C / (1 + u ^ 2)) (Set.Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hG_cont0 hG_deriv hshift_nn hG_inf
  have hG_val := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hG_cont0 hG_deriv hshift_nn hG_inf
  rw [hG0, sub_zero] at hG_val
  have hC_base := t12_inv_one_add_sq_Ioi
  have hC_int : MeasureTheory.IntegrableOn (fun u : ℝ => C / (1 + u ^ 2)) (Set.Ioi 0) := by
    have h : (fun u : ℝ => C / (1 + u ^ 2)) = fun u => C * (1 / (1 + u ^ 2)) := by funext u; ring
    rw [h]
    exact hC_base.1.const_mul C
  have hC_val : (∫ u in Set.Ioi (0 : ℝ), C / (1 + u ^ 2)) = C * (Real.pi / 2) := by
    have h : (fun u : ℝ => C / (1 + u ^ 2)) = fun u => C * (1 / (1 + u ^ 2)) := by
      funext u; ring
    rw [h, MeasureTheory.integral_const_mul, hC_base.2]
  have hint : MeasureTheory.IntegrableOn (fun u : ℝ => Real.log (Ap u * Am u) / (2 * u ^ 2)) (Set.Ioi 0) := by
    have hsub := hG_int.sub hC_int
    refine hsub.congr_fun (fun u _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hval : (∫ u in Set.Ioi (0 : ℝ), Real.log (Ap u * Am u) / (2 * u ^ 2)) = Real.pi * |p| := by
    have hadd := MeasureTheory.integral_add hint hC_int
    change (∫ u in Set.Ioi (0 : ℝ), (Real.log (Ap u * Am u) / (2 * u ^ 2) + C / (1 + u ^ 2))) =
      (∫ u in Set.Ioi (0 : ℝ), Real.log (Ap u * Am u) / (2 * u ^ 2)) +
        ∫ u in Set.Ioi (0 : ℝ), C / (1 + u ^ 2) at hadd
    linarith only [hG_val, hadd, hC_val]
  refine ⟨hint, ?_⟩
  rw [hval]
  field_simp [ne_of_gt Real.pi_pos]

-- Helper: product of a list of nonzero complex numbers is nonzero
private lemma t12_list_prod_ne_zero {α : Type*} (l : List α) (f : α → ℂ)
    (hne : ∀ x ∈ l, f x ≠ 0) : (l.map f).prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_ne_zero (hne a (List.mem_cons_self ..)) (ih fun x hx => hne x (List.mem_cons_of_mem a hx))

-- Helper: log of norm of product of a list of nonzero complex numbers
private lemma t12_log_norm_list_prod {α : Type*} (l : List α) (f : α → ℂ)
    (hne : ∀ x ∈ l, f x ≠ 0) :
    Real.log ‖(l.map f).prod‖ = (l.map (fun x => Real.log ‖f x‖)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, norm_mul]
    have ha_ne : f a ≠ 0 := hne a (List.mem_cons_self ..)
    have htl_ne : (tl.map f).prod ≠ 0 :=
      t12_list_prod_ne_zero tl f fun x hx => hne x (List.mem_cons_of_mem a hx)
    rw [Real.log_mul (norm_ne_zero_iff.mpr ha_ne) (norm_ne_zero_iff.mpr htl_ne),
      ih fun x hx => hne x (List.mem_cons_of_mem a hx)]

-- Helper: integral of list sum on Ioi 0
private lemma t12_integral_list_sum {α : Type*} (l : List α) (f : α → ℝ → ℝ)
    (hint : ∀ x ∈ l, MeasureTheory.IntegrableOn (f x) (Set.Ioi 0)) :
    MeasureTheory.IntegrableOn (fun u => (l.map (fun x => f x u)).sum) (Set.Ioi 0) ∧
    (∫ u in Set.Ioi (0 : ℝ), (l.map (fun x => f x u)).sum) =
      (l.map (fun x => ∫ u in Set.Ioi (0 : ℝ), f x u)).sum := by
  induction l with
  | nil =>
    refine ⟨MeasureTheory.integrableOn_zero, by simp⟩
  | cons a tl ih =>
    have ha := hint a (List.mem_cons_self ..)
    obtain ⟨htl_int, htl_eq⟩ := ih fun x hx => hint x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.sum_cons]
    refine ⟨ha.add htl_int, ?_⟩
    rw [MeasureTheory.integral_add ha htl_int, htl_eq]

-- Part 3: Rational carrier waterbed identity
private lemma t12_rational_waterbed (zr : List ℝ) (zc : List ℂ) (pr : List ℝ) (pc : List ℂ)
    (hzr : ∀ z ∈ zr, z ≠ 0) (hzc : ∀ z ∈ zc, z.re ≠ 0)
    (hpr : ∀ p ∈ pr, p < 0) (hpc : ∀ p ∈ pc, p.re < 0) :
    (1 / Real.pi) *
      (∫ u in Set.Ioi (0 : ℝ),
        Real.log (1 / ‖rationalCarrier zr zc pr pc (Complex.I * (u : ℂ))‖) / u ^ 2) =
      rationalTauEff zr zc pr pc -
        (zr.map (fun z => if 0 < z then z⁻¹ else 0)).sum -
        2 * (zc.map (fun z => if 0 < z.re then (z⁻¹).re else 0)).sum := by
  have hreal_ne : ∀ (a : ℝ) (u : ℝ), a ≠ 0 → (1 : ℂ) - Complex.I * (u : ℂ) / (a : ℂ) ≠ 0 := by
    intro a u _ h
    have hre := congrArg Complex.re h
    simp [Complex.div_ofReal_re] at hre
  have hcx_ne : ∀ (a : ℂ) (u : ℝ), a.re ≠ 0 →
      ((1 : ℂ) - Complex.I * (u : ℂ) / a) * ((1 : ℂ) - Complex.I * (u : ℂ) / starRingEnd ℂ a) ≠ 0 := by
    intro a u ha h
    have ha0 : a ≠ 0 := by intro h0; rw [h0] at ha; simp at ha
    have hbar0 : starRingEnd ℂ a ≠ 0 := by simp [ha0]
    rcases mul_eq_zero.mp h with h1 | h2
    · have heq : Complex.I * (u : ℂ) = a := by
        have := sub_eq_zero.mp h1
        have hmul := congrArg (· * a) this.symm
        simpa [div_mul_cancel₀ _ ha0] using hmul
      have hre := congrArg Complex.re heq
      simp at hre
      exact ha hre.symm
    · have heq : Complex.I * (u : ℂ) = starRingEnd ℂ a := by
        have := sub_eq_zero.mp h2
        have hmul := congrArg (· * starRingEnd ℂ a) this.symm
        simpa [div_mul_cancel₀ _ hbar0] using hmul
      have hre := congrArg Complex.re heq
      simp at hre
      exact ha hre.symm
  let fR : ℝ → ℝ → ℝ := fun a u => Real.log ‖(1 : ℂ) - Complex.I * (u : ℂ) / (a : ℂ)‖ / u ^ 2
  let fC : ℂ → ℝ → ℝ := fun a u =>
    Real.log ‖((1 : ℂ) - Complex.I * (u : ℂ) / a) * ((1 : ℂ) - Complex.I * (u : ℂ) / starRingEnd ℂ a)‖ / u ^ 2
  have hdecomp : ∀ u ∈ Set.Ioi (0 : ℝ),
      Real.log (1 / ‖rationalCarrier zr zc pr pc (Complex.I * (u : ℂ))‖) / u ^ 2 =
        ((pr.map (fun p => fR p u)).sum + (pc.map (fun p => fC p u)).sum) -
        ((zr.map (fun z => fR z u)).sum + (zc.map (fun z => fC z u)).sum) := by
    intro u _
    unfold rationalCarrier
    have hcoe_map : ∀ (l : List ℝ) (g : ℂ → ℂ),
        List.map g (do let a ← l; pure (a : ℂ)) = l.map (fun a : ℝ => g (a : ℂ)) := by
      intro l g
      induction l with
      | nil => rfl
      | cons a tl ih =>
        change g (a : ℂ) :: List.map g (do let x ← tl; pure (x : ℂ)) =
          g (a : ℂ) :: tl.map (fun x : ℝ => g (x : ℂ))
        rw [ih]
    rw [hcoe_map, hcoe_map]
    set N1 : ℂ := (zr.map (fun z : ℝ => (1 : ℂ) - Complex.I * (u : ℂ) / (z : ℂ))).prod
    set N2 : ℂ := (zc.map (fun z : ℂ => ((1 : ℂ) - Complex.I * (u : ℂ) / z) *
      ((1 : ℂ) - Complex.I * (u : ℂ) / starRingEnd ℂ z))).prod
    set D1 : ℂ := (pr.map (fun p : ℝ => (1 : ℂ) - Complex.I * (u : ℂ) / (p : ℂ))).prod
    set D2 : ℂ := (pc.map (fun p : ℂ => ((1 : ℂ) - Complex.I * (u : ℂ) / p) *
      ((1 : ℂ) - Complex.I * (u : ℂ) / starRingEnd ℂ p))).prod
    have hN1_ne : N1 ≠ 0 := t12_list_prod_ne_zero zr _ fun z hz => hreal_ne z u (hzr z hz)
    have hN2_ne : N2 ≠ 0 := t12_list_prod_ne_zero zc _ fun z hz => hcx_ne z u (hzc z hz)
    have hD1_ne : D1 ≠ 0 := t12_list_prod_ne_zero pr _ fun p hp => hreal_ne p u (ne_of_lt (hpr p hp))
    have hD2_ne : D2 ≠ 0 := t12_list_prod_ne_zero pc _ fun p hp => hcx_ne p u (ne_of_lt (hpc p hp))
    have hnorm : ‖-(N1 * N2) / (D1 * D2)‖ = (‖N1‖ * ‖N2‖) / (‖D1‖ * ‖D2‖) := by
      rw [norm_div, norm_neg, norm_mul, norm_mul]
    rw [hnorm, one_div_div, Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr hD1_ne) (norm_ne_zero_iff.mpr hD2_ne))
        (mul_ne_zero (norm_ne_zero_iff.mpr hN1_ne) (norm_ne_zero_iff.mpr hN2_ne)),
      Real.log_mul (norm_ne_zero_iff.mpr hD1_ne) (norm_ne_zero_iff.mpr hD2_ne),
      Real.log_mul (norm_ne_zero_iff.mpr hN1_ne) (norm_ne_zero_iff.mpr hN2_ne)]
    have hlogN1 : Real.log ‖N1‖ = (zr.map (fun z : ℝ => Real.log ‖(1 : ℂ) - Complex.I * (u : ℂ) / (z : ℂ)‖)).sum :=
      t12_log_norm_list_prod zr _ fun z hz => hreal_ne z u (hzr z hz)
    have hlogN2 : Real.log ‖N2‖ = (zc.map (fun z : ℂ => Real.log ‖((1 : ℂ) - Complex.I * (u : ℂ) / z) *
        ((1 : ℂ) - Complex.I * (u : ℂ) / starRingEnd ℂ z)‖)).sum :=
      t12_log_norm_list_prod zc _ fun z hz => hcx_ne z u (hzc z hz)
    have hlogD1 : Real.log ‖D1‖ = (pr.map (fun p : ℝ => Real.log ‖(1 : ℂ) - Complex.I * (u : ℂ) / (p : ℂ)‖)).sum :=
      t12_log_norm_list_prod pr _ fun p hp => hreal_ne p u (ne_of_lt (hpr p hp))
    have hlogD2 : Real.log ‖D2‖ = (pc.map (fun p : ℂ => Real.log ‖((1 : ℂ) - Complex.I * (u : ℂ) / p) *
        ((1 : ℂ) - Complex.I * (u : ℂ) / starRingEnd ℂ p)‖)).sum :=
      t12_log_norm_list_prod pc _ fun p hp => hcx_ne p u (ne_of_lt (hpc p hp))
    rw [hlogN1, hlogN2, hlogD1, hlogD2]
    have hdiv_sum : ∀ {β : Type} (l : List β) (g : β → ℝ),
        (l.map g).sum / u ^ 2 = (l.map (fun x => g x / u ^ 2)).sum := by
      intro β l g
      induction l with
      | nil => simp
      | cons a tl ih => simp [add_div, ih]
    rw [sub_div, add_div, add_div, hdiv_sum, hdiv_sum, hdiv_sum, hdiv_sum]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hdecomp]
  have hpr_s := t12_integral_list_sum pr fR fun p hp =>
    (t12_real_root_integral_and_integrable p (ne_of_lt (hpr p hp))).1
  have hpc_s := t12_integral_list_sum pc fC fun p hp =>
    (t12_conj_pair_integral_and_integrable p (ne_of_lt (hpc p hp))).1
  have hzr_s := t12_integral_list_sum zr fR fun z hz =>
    (t12_real_root_integral_and_integrable z (hzr z hz)).1
  have hzc_s := t12_integral_list_sum zc fC fun z hz =>
    (t12_conj_pair_integral_and_integrable z (hzc z hz)).1
  have hint_split : (∫ x in Set.Ioi (0 : ℝ),
      ((pr.map (fun p => fR p x)).sum + (pc.map (fun p => fC p x)).sum) -
      ((zr.map (fun z => fR z x)).sum + (zc.map (fun z => fC z x)).sum)) =
      ((∫ x in Set.Ioi (0 : ℝ), (pr.map (fun p => fR p x)).sum) +
       (∫ x in Set.Ioi (0 : ℝ), (pc.map (fun p => fC p x)).sum)) -
      ((∫ x in Set.Ioi (0 : ℝ), (zr.map (fun z => fR z x)).sum) +
       (∫ x in Set.Ioi (0 : ℝ), (zc.map (fun z => fC z x)).sum)) := by
    have h1 := MeasureTheory.integral_sub (hpr_s.1.add hpc_s.1) (hzr_s.1.add hzc_s.1)
    have h2 := MeasureTheory.integral_add hpr_s.1 hpc_s.1
    have h3 := MeasureTheory.integral_add hzr_s.1 hzc_s.1
    change (∫ x in Set.Ioi (0 : ℝ),
        ((pr.map (fun p => fR p x)).sum + (pc.map (fun p => fC p x)).sum) -
        ((zr.map (fun z => fR z x)).sum + (zc.map (fun z => fC z x)).sum)) =
      (∫ x in Set.Ioi (0 : ℝ), ((pr.map (fun p => fR p x)).sum + (pc.map (fun p => fC p x)).sum)) -
      (∫ x in Set.Ioi (0 : ℝ), ((zr.map (fun z => fR z x)).sum + (zc.map (fun z => fC z x)).sum)) at h1
    change (∫ x in Set.Ioi (0 : ℝ), ((pr.map (fun p => fR p x)).sum + (pc.map (fun p => fC p x)).sum)) =
      (∫ x in Set.Ioi (0 : ℝ), (pr.map (fun p => fR p x)).sum) +
      (∫ x in Set.Ioi (0 : ℝ), (pc.map (fun p => fC p x)).sum) at h2
    change (∫ x in Set.Ioi (0 : ℝ), ((zr.map (fun z => fR z x)).sum + (zc.map (fun z => fC z x)).sum)) =
      (∫ x in Set.Ioi (0 : ℝ), (zr.map (fun z => fR z x)).sum) +
      (∫ x in Set.Ioi (0 : ℝ), (zc.map (fun z => fC z x)).sum) at h3
    rw [h1, h2, h3]
  rw [hint_split, hpr_s.2, hpc_s.2, hzr_s.2, hzc_s.2]
  have hmul_sum : ∀ {β : Type} (c : ℝ) (l : List β) (g : β → ℝ),
      c * (l.map g).sum = (l.map (fun x => c * g x)).sum := by
    intro β c l g
    induction l with
    | nil => simp
    | cons a tl ih => simp [mul_add, ih]
  rw [mul_sub, mul_add, mul_add,
    hmul_sum (1 / Real.pi) pr, hmul_sum (1 / Real.pi) pc,
    hmul_sum (1 / Real.pi) zr, hmul_sum (1 / Real.pi) zc]
  have hpr_eval : (pr.map (fun p => (1 / Real.pi) * ∫ u in Set.Ioi (0 : ℝ), fR p u)).sum =
      -(1 / 2 : ℝ) * (pr.map (fun p => p⁻¹)).sum := by
    rw [hmul_sum]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    rw [(t12_real_root_integral_and_integrable p (ne_of_lt (hpr p hp))).2,
      abs_of_neg (hpr p hp)]
    field_simp [ne_of_lt (hpr p hp)]
  have hpc_eval : (pc.map (fun p => (1 / Real.pi) * ∫ u in Set.Ioi (0 : ℝ), fC p u)).sum =
      -(pc.map (fun p => (p⁻¹).re)).sum := by
    have hneg : -(pc.map (fun p => (p⁻¹).re)).sum = (pc.map (fun p => -(p⁻¹).re)).sum := by
      have := hmul_sum (-1 : ℝ) pc (fun p => (p⁻¹).re); simpa using this
    rw [hneg]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have hp_ne : p ≠ 0 := by intro h0; rw [h0] at hp; have := hpc 0 hp; simp at this
    rw [(t12_conj_pair_integral_and_integrable p (ne_of_lt (hpc p hp))).2]
    have hre_neg : (p⁻¹).re < 0 := by
      rw [Complex.inv_re]
      exact div_neg_of_neg_of_pos (hpc p hp) (Complex.normSq_pos.mpr hp_ne)
    exact abs_of_neg hre_neg
  have hzr_eval : (zr.map (fun z => (1 / Real.pi) * ∫ u in Set.Ioi (0 : ℝ), fR z u)).sum =
      -(1 / 2 : ℝ) * (zr.map (fun z => z⁻¹)).sum +
        (zr.map (fun z => if 0 < z then z⁻¹ else 0)).sum := by
    have hsum_add : ∀ (l : List ℝ) (g h : ℝ → ℝ),
        (l.map g).sum + (l.map h).sum = (l.map (fun x => g x + h x)).sum := by
      intro l g h; induction l with
      | nil => simp
      | cons a tl ih => simp only [List.map_cons, List.sum_cons]; linarith only [ih]
    rw [hmul_sum, hsum_add]
    congr 1
    refine List.map_congr_left fun z hz => ?_
    rw [(t12_real_root_integral_and_integrable z (hzr z hz)).2]
    by_cases hz0 : 0 < z
    · simp only [hz0, ↓reduceIte, abs_of_pos hz0]; field_simp [ne_of_gt hz0]; ring
    · have hz_neg : z < 0 := lt_of_le_of_ne (not_lt.mp hz0) (hzr z hz)
      simp only [hz0, ↓reduceIte, abs_of_neg hz_neg]; field_simp [ne_of_lt hz_neg]; ring
  have hzc_eval : (zc.map (fun z => (1 / Real.pi) * ∫ u in Set.Ioi (0 : ℝ), fC z u)).sum =
      -(zc.map (fun z => (z⁻¹).re)).sum +
        2 * (zc.map (fun z => if 0 < z.re then (z⁻¹).re else 0)).sum := by
    have hsum_add : ∀ (l : List ℂ) (g h : ℂ → ℝ),
        (l.map g).sum + (l.map h).sum = (l.map (fun x => g x + h x)).sum := by
      intro l g h; induction l with
      | nil => simp
      | cons a tl ih => simp only [List.map_cons, List.sum_cons]; linarith only [ih]
    have hneg : -(zc.map (fun z => (z⁻¹).re)).sum = (zc.map (fun z => -(z⁻¹).re)).sum := by
      have := hmul_sum (-1 : ℝ) zc (fun z => (z⁻¹).re); simpa using this
    rw [hneg, hmul_sum, hsum_add]
    congr 1
    refine List.map_congr_left fun z hz => ?_
    have hz_ne : z ≠ 0 := by intro h0; rw [h0] at hz; have := hzc 0 hz; simp at this
    rw [(t12_conj_pair_integral_and_integrable z (hzc z hz)).2]
    by_cases hz0 : 0 < z.re
    · have hre_pos : 0 < (z⁻¹).re := by
        rw [Complex.inv_re]; exact div_pos hz0 (Complex.normSq_pos.mpr hz_ne)
      simp only [hz0, ↓reduceIte, abs_of_pos hre_pos]; ring
    · have hz_neg : z.re < 0 := lt_of_le_of_ne (not_lt.mp hz0) (hzc z hz)
      have hre_neg : (z⁻¹).re < 0 := by
        rw [Complex.inv_re]; exact div_neg_of_neg_of_pos hz_neg (Complex.normSq_pos.mpr hz_ne)
      simp only [hz0, ↓reduceIte, abs_of_neg hre_neg]; ring
  rw [hpr_eval, hpc_eval, hzr_eval, hzc_eval]
  unfold rationalTauEff
  ring

theorem t12_rational_carrier_waterbed_and_pumped_maxwell_slab :
    (∀ (a : ℝ), a ≠ 0 →
      (1 / Real.pi) *
        (∫ u in Set.Ioi (0 : ℝ),
          Real.log ‖(1 : ℂ) - Complex.I * (u : ℂ) / (a : ℂ)‖ / u ^ 2) = 1 / (2 * |a|)) ∧
    (∀ (a : ℂ), a.re ≠ 0 →
      (1 / Real.pi) *
        (∫ u in Set.Ioi (0 : ℝ),
          Real.log ‖((1 : ℂ) - Complex.I * (u : ℂ) / a) *
            ((1 : ℂ) - Complex.I * (u : ℂ) / starRingEnd ℂ a)‖ / u ^ 2) = |(a⁻¹).re|) ∧
    (∀ (zr : List ℝ) (zc : List ℂ) (pr : List ℝ) (pc : List ℂ),
      (∀ z ∈ zr, z ≠ 0) → (∀ z ∈ zc, z.re ≠ 0) →
      (∀ p ∈ pr, p < 0) → (∀ p ∈ pc, p.re < 0) →
      (1 / Real.pi) *
        (∫ u in Set.Ioi (0 : ℝ),
          Real.log (1 / ‖rationalCarrier zr zc pr pc (Complex.I * (u : ℂ))‖) / u ^ 2) =
        rationalTauEff zr zc pr pc -
          (zr.map (fun z => if 0 < z then z⁻¹ else 0)).sum -
          2 * (zc.map (fun z => if 0 < z.re then (z⁻¹).re else 0)).sum) ∧
    (∀ (b d : ℝ), 0 < b → b < 1 → 0 < d →
      StrictMono (opticalTime b) ∧
      Function.Bijective (opticalTime b) ∧
      (∀ u : ℝ, HasDerivAt (opticalTime b) (1 + b * Real.cos u) u ∧ 0 < 1 + b * Real.cos u) ∧
      (∀ ω : ℝ, ‖pumpedCarrier b d (Complex.I * (ω : ℂ))‖ ≤ 1) ∧
      (∀ s : ℂ,
        pumpedCarrier b d s =
          -(1 / (2 * (Real.pi : ℂ))) *
            ∫ u in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-(s * ((opticalTime b u - opticalTime b (u - 2 * d) : ℝ) : ℂ))) *
                ((1 + b * Real.cos (u - 2 * d) : ℝ) : ℂ)) ∧
      (let dcPower :=
        (1 / (2 * Real.pi)) *
          ∫ u in (0 : ℝ)..(2 * Real.pi),
            (1 + b * Real.cos (u - 2 * d)) ^ 2 / (1 + b * Real.cos u)
       1 ≤ dcPower ∧ (Real.sin d ≠ 0 → 1 < dcPower) ∧ (Real.sin d = 0 → dcPower = 1)) ∧
      ((1 / (4 * Real.pi)) *
        ∫ u in (0 : ℝ)..(2 * Real.pi),
          (opticalTime b u - opticalTime b (u - 2 * d)) * (1 + b * Real.cos u) =
        d + (b ^ 2 / 4) * Real.sin (2 * d)) ∧
      ((1 / (2 * Real.pi)) *
        ∫ u in (0 : ℝ)..(2 * Real.pi), (1 + b * Real.cos u) ^ 2 = 1 + b ^ 2 / 2) ∧
      d + (b ^ 2 / 4) * Real.sin (2 * d) < d * (1 + b ^ 2 / 2)) := by
  refine ⟨fun a ha => (t12_real_root_integral_and_integrable a ha).2,
    fun a ha => (t12_conj_pair_integral_and_integrable a ha).2,
    t12_rational_waterbed, ?_⟩
  intro b d hb0 hb1 hd
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  -- 1. Derivative and positivity of 1 + b cos u
  have hderiv_pos : ∀ u : ℝ,
      HasDerivAt (opticalTime b) (1 + b * Real.cos u) u ∧ 0 < 1 + b * Real.cos u := by
    intro u
    refine ⟨?_, ?_⟩
    · unfold opticalTime
      exact (hasDerivAt_id u).add ((Real.hasDerivAt_sin u).const_mul b)
    · have hcos : -1 ≤ Real.cos u := Real.neg_one_le_cos u
      nlinarith only [hb0, hb1, hcos]
  -- 2. StrictMono
  have hstrict : StrictMono (opticalTime b) :=
    strictMono_of_deriv_pos fun u => by
      rw [(hderiv_pos u).1.deriv]; exact (hderiv_pos u).2
  -- 3. Bijective
  have hbij : Function.Bijective (opticalTime b) := by
    refine ⟨hstrict.injective, fun y => ?_⟩
    have hcont : Continuous (opticalTime b) := by unfold opticalTime; fun_prop
    have hlow : opticalTime b (y - b) ≤ y := by
      unfold opticalTime
      have hsin : Real.sin (y - b) ≤ 1 := Real.sin_le_one _
      nlinarith only [hb0, hsin]
    have hhigh : y ≤ opticalTime b (y + b) := by
      unfold opticalTime
      have hsin : -1 ≤ Real.sin (y + b) := Real.neg_one_le_sin _
      nlinarith only [hb0, hsin]
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc (by linarith only [hb0] : y - b ≤ y + b)
      hcont.continuousOn ⟨hlow, hhigh⟩
    exact ⟨u, hu⟩
  -- Helper integral: ∫_0^{2π} (1 + b cos (u + c)) = 2π
  have hint_cos_shift : ∀ c : ℝ,
      (∫ u in (0 : ℝ)..(2 * Real.pi), (1 + b * Real.cos (u + c))) = 2 * Real.pi := by
    intro c
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ => x + b * Real.sin (x + c)) (1 + b * Real.cos (u + c)) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => x + c) 1 u := (hasDerivAt_id u).add_const c
      convert (hasDerivAt_id u).add ((h1.sin).const_mul b) using 1
      · funext x; simp [add_comm]
      · ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u => 1 + b * Real.cos (u + c)).intervalIntegrable 0 (2 * Real.pi))
    rw [hftc]
    have hper : Real.sin (2 * Real.pi + c) = Real.sin c := by
      rw [add_comm, Real.sin_add_two_pi]
    rw [hper, zero_add, zero_add]; ring
  -- 4. Contractive carrier ‖pumpedCarrier b d (I * ω)‖ ≤ 1
  have hcontr : ∀ ω : ℝ, ‖pumpedCarrier b d (Complex.I * (ω : ℂ))‖ ≤ 1 := by
    intro ω
    unfold pumpedCarrier
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [norm_mul, norm_neg, norm_div, norm_one, norm_mul, hnorm2,
      Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
    have hbound : ‖∫ u in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(Complex.I * (ω : ℂ) * ((opticalTime b u - opticalTime b (u - 2 * d) : ℝ) : ℂ))) *
          ((1 + b * Real.cos u : ℝ) : ℂ)‖ ≤
        ∫ u in (0 : ℝ)..(2 * Real.pi), (1 + b * Real.cos u) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (le_of_lt h2pi_pos) ?_
        ((by fun_prop : Continuous fun u => 1 + b * Real.cos u).intervalIntegrable 0 (2 * Real.pi))
      filter_upwards with u _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hderiv_pos u).2)]
      have hexp_arg : -(Complex.I * (ω : ℂ) * ((opticalTime b u - opticalTime b (u - 2 * d) : ℝ) : ℂ)) =
          ((-(ω * (opticalTime b u - opticalTime b (u - 2 * d))) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp_arg, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hval : (∫ u in (0 : ℝ)..(2 * Real.pi), (1 + b * Real.cos u)) = 2 * Real.pi := by
      simpa using hint_cos_shift 0
    rw [hval] at hbound
    calc 1 / (2 * Real.pi) * ‖∫ u in (0 : ℝ)..(2 * Real.pi), _‖
        ≤ 1 / (2 * Real.pi) * (2 * Real.pi) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = 1 := by field_simp [ne_of_gt Real.pi_pos]
  -- 5. Periodic derivative identity
  have hper_id : ∀ s : ℂ,
      pumpedCarrier b d s =
        -(1 / (2 * (Real.pi : ℂ))) *
          ∫ u in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-(s * ((opticalTime b u - opticalTime b (u - 2 * d) : ℝ) : ℂ))) *
              ((1 + b * Real.cos (u - 2 * d) : ℝ) : ℂ) := by
    intro s
    unfold pumpedCarrier
    congr 1
    by_cases hs : s = 0
    · rw [hs]
      simp only [zero_mul, neg_zero, Complex.exp_zero, one_mul]
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
      congr 1
      have h1 : (∫ u in (0 : ℝ)..(2 * Real.pi), (1 + b * Real.cos u)) = 2 * Real.pi := by
        simpa using hint_cos_shift 0
      have h2 : (∫ u in (0 : ℝ)..(2 * Real.pi), (1 + b * Real.cos (u - 2 * d))) = 2 * Real.pi := by
        simpa [sub_eq_add_neg] using hint_cos_shift (-(2 * d))
      rw [h1, h2]
    · let Δ : ℝ → ℝ := fun u => opticalTime b u - opticalTime b (u - 2 * d)
      let G : ℝ → ℂ := fun u => Complex.exp (-(s * (Δ u : ℂ)))
      have hΔ_d : ∀ u : ℝ, HasDerivAt Δ ((1 + b * Real.cos u) - (1 + b * Real.cos (u - 2 * d))) u := by
        intro u
        have h1 := (hderiv_pos u).1
        have h2 : HasDerivAt (fun x : ℝ => opticalTime b (x - 2 * d)) (1 + b * Real.cos (u - 2 * d)) u := by
          have hsub : HasDerivAt (fun x : ℝ => x - 2 * d) 1 u := (hasDerivAt_id u).sub_const (2 * d)
          convert (hderiv_pos (u - 2 * d)).1.comp u hsub using 1
          · funext x; simp [sub_eq_add_neg]
          · ring
        exact h1.sub h2
      have hG_d : ∀ u ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt G
            ((-s) * (G u * ((1 + b * Real.cos u : ℝ) : ℂ) -
              G u * ((1 + b * Real.cos (u - 2 * d) : ℝ) : ℂ))) u := by
        intro u _
        have h1 : HasDerivAt (fun x : ℝ => (Δ x : ℂ))
            ((((1 + b * Real.cos u) - (1 + b * Real.cos (u - 2 * d)) : ℝ) : ℂ)) u :=
          (hΔ_d u).ofReal_comp
        have h2 : HasDerivAt (fun x : ℝ => -(s * (Δ x : ℂ)))
            ((-s) * ((((1 + b * Real.cos u) - (1 + b * Real.cos (u - 2 * d)) : ℝ) : ℂ))) u := by
          convert (h1.const_mul s).neg using 1; ring
        convert h2.cexp using 1
        dsimp only [G]; push_cast; ring
      have hG_cont : Continuous (fun u : ℝ =>
          (-s) * (G u * ((1 + b * Real.cos u : ℝ) : ℂ) -
            G u * ((1 + b * Real.cos (u - 2 * d) : ℝ) : ℂ))) := by
        dsimp only [G, Δ, opticalTime]; fun_prop
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_d
        (hG_cont.intervalIntegrable 0 (2 * Real.pi))
      have hG_per : G (2 * Real.pi) = G 0 := by
        dsimp only [G]
        have hΔ_per : Δ (2 * Real.pi) = Δ 0 := by
          dsimp only [Δ, opticalTime]
          have h1 : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
          have h2 : Real.sin (2 * Real.pi - 2 * d) = Real.sin (0 - 2 * d) := by
            rw [show 2 * Real.pi - 2 * d = (0 - 2 * d) + 2 * Real.pi by ring, Real.sin_add_two_pi]
          rw [h1, h2, Real.sin_zero]; ring
        rw [hΔ_per]
      rw [hG_per, sub_self, intervalIntegral.integral_const_mul] at hftc
      have hdiff_zero : (∫ u in (0 : ℝ)..(2 * Real.pi),
          (G u * ((1 + b * Real.cos u : ℝ) : ℂ) -
            G u * ((1 + b * Real.cos (u - 2 * d) : ℝ) : ℂ))) = 0 := by
        rcases mul_eq_zero.mp hftc with hns | hint0
        · exact absurd (neg_eq_zero.mp hns) hs
        · exact hint0
      have hi1 : IntervalIntegrable (fun u : ℝ => G u * ((1 + b * Real.cos u : ℝ) : ℂ))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (by dsimp only [G, Δ, opticalTime]; fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
      have hi2 : IntervalIntegrable (fun u : ℝ => G u * ((1 + b * Real.cos (u - 2 * d) : ℝ) : ℂ))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (by dsimp only [G, Δ, opticalTime]; fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
      rw [intervalIntegral.integral_sub hi1 hi2] at hdiff_zero
      exact sub_eq_zero.mp hdiff_zero
  -- 6. Strict DC non-passivity
  have hdc_power :
      let dcPower :=
        (1 / (2 * Real.pi)) *
          ∫ u in (0 : ℝ)..(2 * Real.pi),
            (1 + b * Real.cos (u - 2 * d)) ^ 2 / (1 + b * Real.cos u)
      1 ≤ dcPower ∧ (Real.sin d ≠ 0 → 1 < dcPower) ∧ (Real.sin d = 0 → dcPower = 1) := by
    dsimp only
    let hsq : ℝ → ℝ := fun u => (b * (Real.cos (u - 2 * d) - Real.cos u)) ^ 2 / (1 + b * Real.cos u)
    have hhsq_cont : Continuous hsq := by
      dsimp only [hsq]
      exact (by fun_prop : Continuous fun u => (b * (Real.cos (u - 2 * d) - Real.cos u)) ^ 2).div
        (by fun_prop) fun u => ne_of_gt (hderiv_pos u).2
    have hsplit_pt : ∀ u : ℝ,
        (1 + b * Real.cos (u - 2 * d)) ^ 2 / (1 + b * Real.cos u) =
          (1 + b * Real.cos u) + 2 * b * (Real.cos (u - 2 * d) - Real.cos u) + hsq u := by
      intro u
      have hpos := ne_of_gt (hderiv_pos u).2
      dsimp only [hsq]
      field_simp [hpos]; ring
    have hint_lin : (∫ u in (0 : ℝ)..(2 * Real.pi),
        2 * b * (Real.cos (u - 2 * d) - Real.cos u)) = 0 := by
      have hd_l : ∀ u ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun x : ℝ => 2 * b * (Real.sin (x - 2 * d) - Real.sin x))
            (2 * b * (Real.cos (u - 2 * d) - Real.cos u)) u := by
        intro u _
        have h1 : HasDerivAt (fun x : ℝ => Real.sin (x - 2 * d)) (Real.cos (u - 2 * d)) u := by
          simpa using ((hasDerivAt_id u).sub_const (2 * d)).sin
        exact (h1.sub (Real.hasDerivAt_sin u)).const_mul (2 * b)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_l
        ((by fun_prop : Continuous fun u => 2 * b * (Real.cos (u - 2 * d) - Real.cos u)).intervalIntegrable 0 (2 * Real.pi))
      rw [hftc, Real.sin_two_pi, Real.sin_zero]
      have hper : Real.sin (2 * Real.pi - 2 * d) = Real.sin (0 - 2 * d) := by
        rw [show 2 * Real.pi - 2 * d = (0 - 2 * d) + 2 * Real.pi by ring, Real.sin_add_two_pi]
      rw [hper]; ring
    have hdc_eq : (1 / (2 * Real.pi)) *
        (∫ u in (0 : ℝ)..(2 * Real.pi),
          (1 + b * Real.cos (u - 2 * d)) ^ 2 / (1 + b * Real.cos u)) =
        1 + (1 / (2 * Real.pi)) * (∫ u in (0 : ℝ)..(2 * Real.pi), hsq u) := by
      have hcongr : (∫ u in (0 : ℝ)..(2 * Real.pi),
          (1 + b * Real.cos (u - 2 * d)) ^ 2 / (1 + b * Real.cos u)) =
          ∫ u in (0 : ℝ)..(2 * Real.pi),
            ((1 + b * Real.cos u) + 2 * b * (Real.cos (u - 2 * d) - Real.cos u) + hsq u) :=
        intervalIntegral.integral_congr fun u _ => hsplit_pt u
      rw [hcongr]
      have hi1 : IntervalIntegrable (fun u => 1 + b * Real.cos u) MeasureTheory.volume 0 (2 * Real.pi) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
      have hi2 : IntervalIntegrable (fun u => 2 * b * (Real.cos (u - 2 * d) - Real.cos u))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
      have hi3 : IntervalIntegrable hsq MeasureTheory.volume 0 (2 * Real.pi) :=
        hhsq_cont.intervalIntegrable 0 (2 * Real.pi)
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        hint_lin, add_zero, show (∫ u in (0 : ℝ)..(2 * Real.pi), (1 + b * Real.cos u)) = 2 * Real.pi by
          simpa using hint_cos_shift 0]
      field_simp [ne_of_gt Real.pi_pos]
    rw [hdc_eq]
    have hhsq_nn : ∀ u : ℝ, 0 ≤ hsq u := fun u =>
      div_nonneg (sq_nonneg _) (le_of_lt (hderiv_pos u).2)
    refine ⟨?_, ?_, ?_⟩
    · have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..(2 * Real.pi), hsq u :=
        intervalIntegral.integral_nonneg (le_of_lt h2pi_pos) fun u _ => hhsq_nn u
      have : 0 ≤ (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), hsq u :=
        mul_nonneg (by positivity) hint_nn
      linarith only [this]
    · intro hsin_ne
      have hh0_pos : 0 < hsq 0 := by
        dsimp only [hsq]
        have hcos_diff : Real.cos (0 - 2 * d) - Real.cos 0 = -(2 * Real.sin d ^ 2) := by
          rw [zero_sub, Real.cos_neg, Real.cos_zero, Real.cos_two_mul']
          have hsc := Real.sin_sq_add_cos_sq d
          linarith only [hsc]
        rw [hcos_diff]
        have hnum : 0 < (b * -(2 * Real.sin d ^ 2)) ^ 2 :=
          sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hb0)
            (neg_ne_zero.mpr (mul_ne_zero two_ne_zero (pow_ne_zero 2 hsin_ne))))
        exact div_pos hnum (hderiv_pos 0).2
      have hint_pos : 0 < ∫ u in (0 : ℝ)..(2 * Real.pi), hsq u :=
        intervalIntegral.integral_pos h2pi_pos hhsq_cont.continuousOn
          (fun u _ => hhsq_nn u) ⟨0, Set.left_mem_Icc.mpr (le_of_lt h2pi_pos), hh0_pos⟩
      have : 0 < (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), hsq u :=
        mul_pos (by positivity) hint_pos
      linarith only [this]
    · intro hsin0
      have hzero : ∀ u : ℝ, hsq u = 0 := by
        intro u
        dsimp only [hsq]
        have hcos_eq : Real.cos (u - 2 * d) = Real.cos u := by
          rw [Real.cos_sub, Real.cos_two_mul', Real.sin_two_mul, hsin0]
          have hcos2 : Real.cos d ^ 2 = 1 := by
            have := Real.sin_sq_add_cos_sq d; rw [hsin0] at this; linarith only [this]
          rw [hcos2]; ring
        rw [hcos_eq, sub_self, mul_zero, zero_pow two_ne_zero, zero_div]
      simp [hzero]
  -- 7. Exact τ_eff integral
  have htau_eq : (1 / (4 * Real.pi)) *
      (∫ u in (0 : ℝ)..(2 * Real.pi),
        (opticalTime b u - opticalTime b (u - 2 * d)) * (1 + b * Real.cos u)) =
      d + (b ^ 2 / 4) * Real.sin (2 * d) := by
    let H : ℝ → ℝ := fun u =>
      (2 * d + (b ^ 2 / 2) * Real.sin (2 * d)) * u + 2 * d * b * Real.sin u -
        b * Real.cos u + b * Real.cos (u - 2 * d) + (b ^ 2 / 2) * Real.sin u ^ 2 +
        (b ^ 2 / 4) * Real.cos (2 * u - 2 * d)
    have hH_d : ∀ u ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt H ((opticalTime b u - opticalTime b (u - 2 * d)) * (1 + b * Real.cos u)) u := by
      intro u _
      have hd1 : HasDerivAt (fun x : ℝ => (2 * d + (b ^ 2 / 2) * Real.sin (2 * d)) * x)
          (2 * d + (b ^ 2 / 2) * Real.sin (2 * d)) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * d + (b ^ 2 / 2) * Real.sin (2 * d))
      have hd2 : HasDerivAt (fun x : ℝ => 2 * d * b * Real.sin x) (2 * d * b * Real.cos u) u :=
        (Real.hasDerivAt_sin u).const_mul (2 * d * b)
      have hd3 : HasDerivAt (fun x : ℝ => b * Real.cos x) (b * (-Real.sin u)) u :=
        (Real.hasDerivAt_cos u).const_mul b
      have hd4 : HasDerivAt (fun x : ℝ => b * Real.cos (x - 2 * d)) (b * (-Real.sin (u - 2 * d))) u := by
        have hsub : HasDerivAt (fun x : ℝ => x - 2 * d) 1 u := (hasDerivAt_id u).sub_const (2 * d)
        simpa using (hsub.cos).const_mul b
      have hd5 : HasDerivAt (fun x : ℝ => (b ^ 2 / 2) * Real.sin x ^ 2)
          ((b ^ 2 / 2) * (2 * Real.sin u * Real.cos u)) u := by
        have hsq : HasDerivAt (fun x : ℝ => Real.sin x ^ 2) (2 * Real.sin u ^ 1 * Real.cos u) u :=
          (Real.hasDerivAt_sin u).pow 2
        simpa using hsq.const_mul (b ^ 2 / 2)
      have hd6 : HasDerivAt (fun x : ℝ => (b ^ 2 / 4) * Real.cos (2 * x - 2 * d))
          ((b ^ 2 / 4) * (-Real.sin (2 * u - 2 * d) * 2)) u := by
        have hlin : HasDerivAt (fun x : ℝ => 2 * x - 2 * d) 2 u := by
          simpa using ((hasDerivAt_id u).const_mul 2).sub_const (2 * d)
        exact (hlin.cos).const_mul (b ^ 2 / 4)
      convert ((((hd1.add hd2).sub hd3).add hd4).add hd5).add hd6 using 1
      have htrig : Real.sin (2 * u - 2 * d) - Real.sin (2 * d) = 2 * Real.sin (u - 2 * d) * Real.cos u := by
        have h1 := Real.sin_add (u - 2 * d) u
        have h2 := Real.sin_sub (u - 2 * d) u
        rw [show (u - 2 * d) + u = 2 * u - 2 * d by ring] at h1
        rw [show (u - 2 * d) - u = -(2 * d) by ring, Real.sin_neg] at h2
        linarith only [h1, h2]
      unfold opticalTime
      linear_combination (b ^ 2 / 2) * htrig
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_d
      ((by unfold opticalTime; fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi))
    rw [hftc]
    dsimp only [H]
    have hs1 : Real.cos (2 * Real.pi - 2 * d) = Real.cos (0 - 2 * d) := by
      rw [show 2 * Real.pi - 2 * d = (0 - 2 * d) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    have hs2 : Real.cos (2 * (2 * Real.pi) - 2 * d) = Real.cos (2 * 0 - 2 * d) := by
      rw [show 2 * (2 * Real.pi) - 2 * d = (2 * 0 - 2 * d) + 2 * Real.pi + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_add_two_pi]
    rw [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero, hs1, hs2]
    field_simp [ne_of_gt Real.pi_pos]
    ring
  -- 8. Exact ⟨n⟩_t integral
  have hn_avg : (1 / (2 * Real.pi)) *
      (∫ u in (0 : ℝ)..(2 * Real.pi), (1 + b * Real.cos u) ^ 2) = 1 + b ^ 2 / 2 := by
    let K : ℝ → ℝ := fun u => (1 + b ^ 2 / 2) * u + 2 * b * Real.sin u + (b ^ 2 / 4) * Real.sin (2 * u)
    have hK_d : ∀ u ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt K ((1 + b * Real.cos u) ^ 2) u := by
      intro u _
      have hd1 : HasDerivAt (fun x : ℝ => (1 + b ^ 2 / 2) * x) (1 + b ^ 2 / 2) u := by
        simpa using (hasDerivAt_id u).const_mul (1 + b ^ 2 / 2)
      have hd2 : HasDerivAt (fun x : ℝ => 2 * b * Real.sin x) (2 * b * Real.cos u) u :=
        (Real.hasDerivAt_sin u).const_mul (2 * b)
      have hd3 : HasDerivAt (fun x : ℝ => (b ^ 2 / 4) * Real.sin (2 * x))
          ((b ^ 2 / 4) * (Real.cos (2 * u) * 2)) u := by
        have hlin : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
          simpa using (hasDerivAt_id u).const_mul 2
        exact (hlin.sin).const_mul (b ^ 2 / 4)
      convert (hd1.add hd2).add hd3 using 1
      rw [Real.cos_two_mul]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hK_d
      ((by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi))
    rw [hftc]
    dsimp only [K]
    have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_two_pi]
    simp only [hsin4, Real.sin_two_pi, mul_zero, Real.sin_zero, add_zero, sub_zero]
    field_simp [ne_of_gt Real.pi_pos]
  -- 9. Strict sub-static delay bound
  have hstrict_delay : d + (b ^ 2 / 4) * Real.sin (2 * d) < d * (1 + b ^ 2 / 2) := by
    have hsin_lt : Real.sin (2 * d) < 2 * d := Real.sin_lt (by linarith only [hd])
    have hb2 : 0 < b ^ 2 / 4 := by positivity
    nlinarith only [hsin_lt, hb2]
  exact ⟨hstrict, hbij, hderiv_pos, hcontr, hper_id, hdc_power, htau_eq, hn_avg, hstrict_delay⟩

end CausalLimits
