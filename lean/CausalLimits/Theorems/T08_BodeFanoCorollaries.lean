-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CausalLimits.Core.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace CausalLimits

open scoped ComplexOrder

/-!
# Proof of T08 — Bode--Fano Corollaries, Hadamard Gram Domination, and Prescribed-Pulse Supremum
-/

private lemma t08_strictConvex_neg_log :
    StrictConvexOn ℝ (Set.Ico (0 : ℝ) 1) (fun p => -Real.log (1 - p)) := by
  refine ⟨convex_Ico 0 1, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hx' : 0 < 1 - x := by linarith only [hx.2]
  have hy' : 0 < 1 - y := by linarith only [hy.2]
  have hne' : 1 - x ≠ 1 - y := fun h => hxy (by linarith only [h])
  set m : ℝ := a * (1 - x) + b * (1 - y)
  have hm_pos : 0 < m := by positivity
  have hm_eq : m = 1 - (a * x + b * y) := by dsimp only [m]; nlinarith only [hab]
  have hxm_ne : (1 - x) / m ≠ 1 := by
    intro h
    have h1 : 1 - x = m := (div_eq_one_iff_eq (ne_of_gt hm_pos)).mp h
    have h2 : b * ((1 - x) - (1 - y)) = 0 := by
      dsimp only [m] at h1
      linear_combination (1 - x) * hab + h1
    rcases mul_eq_zero.mp h2 with hb0 | hdiff
    · linarith only [hb, hb0]
    · exact hne' (by linarith only [hdiff])
  have hym_ne : (1 - y) / m ≠ 1 := by
    intro h
    have h1 : 1 - y = m := (div_eq_one_iff_eq (ne_of_gt hm_pos)).mp h
    have h2 : a * ((1 - y) - (1 - x)) = 0 := by
      dsimp only [m] at h1
      linear_combination (1 - y) * hab + h1
    rcases mul_eq_zero.mp h2 with ha0 | hdiff
    · linarith only [ha, ha0]
    · exact hne' (by linarith only [hdiff])
  have hlogx : Real.log ((1 - x) / m) < (1 - x) / m - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hx' hm_pos) hxm_ne
  have hlogy : Real.log ((1 - y) / m) < (1 - y) / m - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hy' hm_pos) hym_ne
  rw [Real.log_div (ne_of_gt hx') (ne_of_gt hm_pos)] at hlogx
  rw [Real.log_div (ne_of_gt hy') (ne_of_gt hm_pos)] at hlogy
  have hsum_rhs : a * ((1 - x) / m - 1) + b * ((1 - y) / m - 1) = 0 := by
    have hm_ne : m ≠ 0 := ne_of_gt hm_pos
    field_simp [hm_ne]
    dsimp only [m]
    linear_combination -(a * (1 - x) + b * (1 - y)) * hab
  have hlt : a * (Real.log (1 - x) - Real.log m) + b * (Real.log (1 - y) - Real.log m) < 0 := by
    have h1 := mul_lt_mul_of_pos_left hlogx ha
    have h2 := mul_lt_mul_of_pos_left hlogy hb
    linarith only [h1, h2, hsum_rhs]
  simp only [smul_eq_mul]
  rw [← hm_eq]
  have hrew : a * (Real.log (1 - x) - Real.log m) + b * (Real.log (1 - y) - Real.log m) =
      (a * Real.log (1 - x) + b * Real.log (1 - y)) - Real.log m := by
    linear_combination -Real.log m * hab
  linarith only [hlt, hrew]

private lemma t08_scalar_bode_fano (N : ℕ) (α T : ℝ) (p : Fin N → ℝ)
    (w : Fin N → ℝ → ℝ) (η : ℝ → ℝ)
    (hα : 0 < α) (hT : 0 < T)
    (hp : ∀ j, 0 ≤ p j ∧ p j < 1)
    (hsum_p : (∑ j : Fin N, -Real.log (1 - p j)) ≤ 2 * α * T)
    (heven : ∀ ω, η (-ω) = η ω)
    (hw_int : ∀ j, MeasureTheory.Integrable (w j))
    (hw_nn : ∀ j ω, 0 ≤ w j ω)
    (hw_sum : ∀ ω, (∑ j : Fin N, w j ω) ≤ 1)
    (hη : ∀ ω, η ω = ∑ j : Fin N, w j ω * p j)
    (hw_val : ∀ j, (∫ ω : ℝ, w j ω) = 2 * Real.pi / T)
    (hη_int : MeasureTheory.Integrable (fun ω => -Real.log (1 - η ω))) :
    (∫ ω in Set.Ioi (0 : ℝ), -(1 / 2 : ℝ) * Real.log (1 - η ω)) ≤ Real.pi * α := by
  let q : ℝ → ℝ := fun x => -Real.log (1 - x)
  have hq_conv : ConvexOn ℝ (Set.Ico (0 : ℝ) 1) q := t08_strictConvex_neg_log.convexOn
  have hpt : ∀ ω : ℝ, q (η ω) ≤ ∑ j : Fin N, w j ω * q (p j) := by
    intro ω
    let wt : Option (Fin N) → ℝ := fun o => match o with
      | none => 1 - ∑ j : Fin N, w j ω
      | some j => w j ω
    let pt : Option (Fin N) → ℝ := fun o => match o with
      | none => 0
      | some j => p j
    have hwt_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin N))), 0 ≤ wt o := by
      intro o _; cases o with
      | none => simp only [wt]; linarith only [hw_sum ω]
      | some j => exact hw_nn j ω
    have hwt_sum : ∑ o ∈ (Finset.univ : Finset (Option (Fin N))), wt o = 1 := by
      rw [Fintype.sum_option]; dsimp only [wt]; ring
    have hpt_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin N))), pt o ∈ Set.Ico (0 : ℝ) 1 := by
      intro o _; cases o with
      | none => exact ⟨le_rfl, zero_lt_one⟩
      | some j => exact hp j
    have hjen := hq_conv.map_sum_le hwt_nn hwt_sum hpt_mem
    rw [Fintype.sum_option, Fintype.sum_option] at hjen
    simp only [wt, pt, smul_eq_mul, mul_zero, zero_add] at hjen
    have hq0 : q 0 = 0 := by simp [q]
    rw [hq0, mul_zero, zero_add, ← hη ω] at hjen
    exact hjen
  have hint_rhs : MeasureTheory.Integrable (fun ω => ∑ j : Fin N, w j ω * q (p j)) :=
    MeasureTheory.integrable_finsetSum _ fun j _ => (hw_int j).mul_const (q (p j))
  have hint_le : (∫ ω : ℝ, q (η ω)) ≤ ∫ ω : ℝ, ∑ j : Fin N, w j ω * q (p j) :=
    MeasureTheory.integral_mono hη_int hint_rhs hpt
  have hrhs_eval : (∫ ω : ℝ, ∑ j : Fin N, w j ω * q (p j)) =
      (2 * Real.pi / T) * ∑ j : Fin N, q (p j) := by
    rw [MeasureTheory.integral_finsetSum _ fun j _ => (hw_int j).mul_const (q (p j))]
    simp_rw [MeasureTheory.integral_mul_const, hw_val, ← Finset.mul_sum]
  have hfull_le : (∫ ω : ℝ, q (η ω)) ≤ 4 * Real.pi * α := by
    rw [hrhs_eval] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hsum_p (by positivity : 0 ≤ 2 * Real.pi / T)
    have hsimp : (2 * Real.pi / T) * (2 * α * T) = 4 * Real.pi * α := by
      field_simp [ne_of_gt hT]; ring
    linarith only [hint_le, hmul, hsimp]
  have hsplit : (∫ ω : ℝ, q (η ω)) =
      (∫ ω in Set.Iic (0 : ℝ), q (η ω)) + (∫ ω in Set.Ioi (0 : ℝ), q (η ω)) := by
    rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hη_int.integrableOn hη_int.integrableOn, Set.Iic_union_Ioi, MeasureTheory.Measure.restrict_univ]
  have heven_int : (∫ ω in Set.Iic (0 : ℝ), q (η ω)) = ∫ ω in Set.Ioi (0 : ℝ), q (η ω) := by
    have h0 := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := fun x => q (η x))
    simp only [neg_zero] at h0
    rw [← h0]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun ω _ => by rw [heven ω]
  have hIoi_le : (∫ ω in Set.Ioi (0 : ℝ), q (η ω)) ≤ 2 * Real.pi * α := by
    linarith only [hfull_le, hsplit, heven_int]
  have hhalf : (∫ ω in Set.Ioi (0 : ℝ), -(1 / 2 : ℝ) * Real.log (1 - η ω)) =
      (1 / 2 : ℝ) * ∫ ω in Set.Ioi (0 : ℝ), q (η ω) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun ω _ => by
      dsimp only [q]; ring
  rw [hhalf]
  linarith only [hIoi_le]

private lemma t08_lti_saturation (α : ℝ) (hα : 0 < α) :
    (∫ ω in Set.Ioi (0 : ℝ),
      -(1 / 2 : ℝ) * Real.log (1 - 4 * α ^ 2 / (4 * α ^ 2 + ω ^ 2))) = Real.pi * α := by
  set c : ℝ := 2 * α
  have hc : 0 < c := by dsimp only [c]; linarith
  have hpt : ∀ ω ∈ Set.Ioi (0 : ℝ),
      -(1 / 2 : ℝ) * Real.log (1 - 4 * α ^ 2 / (4 * α ^ 2 + ω ^ 2)) =
        (1 / 2 : ℝ) * Real.log (1 + c ^ 2 / ω ^ 2) := by
    intro ω hω
    have hω0 : 0 < ω := hω
    have hden : 0 < 4 * α ^ 2 + ω ^ 2 := by positivity
    have hrew : 1 - 4 * α ^ 2 / (4 * α ^ 2 + ω ^ 2) = (1 + c ^ 2 / ω ^ 2)⁻¹ := by
      dsimp only [c]
      field_simp [ne_of_gt hden, ne_of_gt hω0]
      ring
    rw [hrew, Real.log_inv]; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt]
  let F : ℝ → ℝ := fun ω => (ω / 2) * Real.log (1 + c ^ 2 / ω ^ 2) + c * Real.arctan (ω / c)
  have hF_deriv : ∀ ω ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F ((1 / 2 : ℝ) * Real.log (1 + c ^ 2 / ω ^ 2)) ω := by
    intro ω hω
    have hω0 : 0 < ω := hω
    have harg_pos : 0 < 1 + c ^ 2 / ω ^ 2 := by positivity
    have hd1 : HasDerivAt (fun x => x / 2) (1 / 2) ω := by
      simpa using (hasDerivAt_id ω).div_const 2
    have hd_inv : HasDerivAt (fun x => c ^ 2 / x ^ 2) (-(2 * c ^ 2 / ω ^ 3)) ω := by
      have hpow : HasDerivAt (fun x => x ^ 2) (2 * ω) ω := by
        simpa using hasDerivAt_pow 2 ω
      have hdiv := hpow.inv (ne_of_gt (sq_pos_of_pos hω0))
      have hmul := hdiv.const_mul (c ^ 2)
      convert hmul using 1
      · funext x; simp [div_eq_mul_inv]
      · field_simp [ne_of_gt hω0]
    have hd_log : HasDerivAt (fun x => Real.log (1 + c ^ 2 / x ^ 2))
        (-(2 * c ^ 2 / ω ^ 3) / (1 + c ^ 2 / ω ^ 2)) ω :=
      (hd_inv.const_add 1).log (ne_of_gt harg_pos)
    have hd_term1 := hd1.mul hd_log
    have hd_atan : HasDerivAt (fun x => c * Real.arctan (x / c))
        (c * (1 / (1 + (ω / c) ^ 2) * (1 / c))) ω := by
      have hdiv : HasDerivAt (fun x => x / c) (1 / c) ω := by
        simpa using (hasDerivAt_id ω).div_const c
      exact (hdiv.arctan).const_mul c
    convert hd_term1.add hd_atan using 1
    field_simp [ne_of_gt hω0, ne_of_gt hc, ne_of_gt harg_pos]
    ring
  have hF_0 : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hterm1 : Filter.Tendsto (fun ω : ℝ => (ω / 2) * Real.log (1 + c ^ 2 / ω ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hupper : Filter.Tendsto
          (fun ω : ℝ => 2 * Real.sqrt (Real.sqrt 2 * c) * Real.sqrt ω)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hcont : ContinuousAt (fun ω : ℝ => 2 * Real.sqrt (Real.sqrt 2 * c) * Real.sqrt ω) 0 :=
          continuousAt_const.mul Real.continuous_sqrt.continuousAt
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with ω hω
        have hω0 : 0 < ω := hω
        have h1 : 1 ≤ 1 + c ^ 2 / ω ^ 2 := by linarith [show 0 ≤ c ^ 2 / ω ^ 2 by positivity]
        exact mul_nonneg (by positivity) (Real.log_nonneg h1)
      · have hmem : Set.Ioo (0 : ℝ) c ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
          Ioo_mem_nhdsGT hc
        filter_upwards [hmem] with ω hω
        have hω0 : 0 < ω := hω.1
        have hωc : ω < c := hω.2
        set u : ℝ := Real.sqrt (Real.sqrt (1 + c ^ 2 / ω ^ 2))
        have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
        have hu4 : u ^ 4 = 1 + c ^ 2 / ω ^ 2 := by
          have h1 : u ^ 2 = Real.sqrt (1 + c ^ 2 / ω ^ 2) := Real.sq_sqrt (Real.sqrt_nonneg _)
          have h2 : (u ^ 2) ^ 2 = 1 + c ^ 2 / ω ^ 2 := by
            rw [h1, Real.sq_sqrt (by positivity)]
          linarith only [h2, show u ^ 4 = (u ^ 2) ^ 2 by ring]
        have hlog_le : Real.log (1 + c ^ 2 / ω ^ 2) ≤ 4 * u := by
          rw [← hu4, Real.log_pow]
          have hlu := Real.log_le_sub_one_of_pos hu_pos
          push_cast; linarith only [hlu]
        have hle1 : 1 + c ^ 2 / ω ^ 2 ≤ (Real.sqrt 2 * c / ω) ^ 2 := by
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hcw : ω ^ 2 ≤ c ^ 2 := by nlinarith only [hω0, hωc]
          have h1 : 1 ≤ c ^ 2 / ω ^ 2 := (one_le_div (sq_pos_of_pos hω0)).mpr hcw
          have hrhs : (Real.sqrt 2 * c / ω) ^ 2 = 2 * (c ^ 2 / ω ^ 2) := by
            rw [div_pow, mul_pow, hsq2]; ring
          linarith only [h1, hrhs]
        have hsqrt1 : Real.sqrt (1 + c ^ 2 / ω ^ 2) ≤ Real.sqrt 2 * c / ω :=
          (Real.sqrt_le_sqrt hle1).trans (le_of_eq (Real.sqrt_sq (by positivity)))
        have hu_le : u ≤ Real.sqrt (Real.sqrt 2 * c) / Real.sqrt ω := by
          calc u = Real.sqrt (Real.sqrt (1 + c ^ 2 / ω ^ 2)) := rfl
            _ ≤ Real.sqrt (Real.sqrt 2 * c / ω) := Real.sqrt_le_sqrt hsqrt1
            _ = Real.sqrt (Real.sqrt 2 * c) / Real.sqrt ω := Real.sqrt_div (by positivity) ω
        have hsqw : ω / Real.sqrt ω = Real.sqrt ω := by
          have hne : Real.sqrt ω ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hω0)
          rw [div_eq_iff hne, Real.mul_self_sqrt (le_of_lt hω0)]
        calc (ω / 2) * Real.log (1 + c ^ 2 / ω ^ 2)
            ≤ (ω / 2) * (4 * u) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ ≤ (ω / 2) * (4 * (Real.sqrt (Real.sqrt 2 * c) / Real.sqrt ω)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_le (by norm_num)) (by positivity)
          _ = 2 * Real.sqrt (Real.sqrt 2 * c) * (ω / Real.sqrt ω) := by ring
          _ = 2 * Real.sqrt (Real.sqrt 2 * c) * Real.sqrt ω := by rw [hsqw]
    have hterm2 : Filter.Tendsto (fun ω : ℝ => c * Real.arctan (ω / c))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hcont : ContinuousAt (fun ω : ℝ => c * Real.arctan (ω / c)) 0 :=
        continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp (continuousAt_id.div_const c))
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa [F] using hterm1.add hterm2
  have hF_inf : Filter.Tendsto F Filter.atTop (nhds (Real.pi * α)) := by
    have hterm1 : Filter.Tendsto (fun ω : ℝ => (ω / 2) * Real.log (1 + c ^ 2 / ω ^ 2))
        Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Filter.Tendsto (fun ω : ℝ => c ^ 2 / (2 * ω)) Filter.atTop (nhds 0) from
          tendsto_const_nhds.div_atTop (Filter.tendsto_id.const_mul_atTop (by norm_num))) ?_ ?_
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ω hω
        have h1 : 1 ≤ 1 + c ^ 2 / ω ^ 2 := by linarith [show 0 ≤ c ^ 2 / ω ^ 2 by positivity]
        exact mul_nonneg (by positivity) (Real.log_nonneg h1)
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ω hω
        have hlog : Real.log (1 + c ^ 2 / ω ^ 2) ≤ c ^ 2 / ω ^ 2 := by
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + c ^ 2 / ω ^ 2)
          linarith only [this]
        calc (ω / 2) * Real.log (1 + c ^ 2 / ω ^ 2)
            ≤ (ω / 2) * (c ^ 2 / ω ^ 2) := mul_le_mul_of_nonneg_left hlog (by positivity)
          _ = c ^ 2 / (2 * ω) := by field_simp [ne_of_gt hω]
    have hterm2 : Filter.Tendsto (fun ω : ℝ => c * Real.arctan (ω / c))
        Filter.atTop (nhds (Real.pi * α)) := by
      have hdiv : Filter.Tendsto (fun ω : ℝ => ω / c) Filter.atTop Filter.atTop := by
        simpa [div_eq_mul_inv] using Filter.tendsto_id.atTop_mul_const (inv_pos.mpr hc)
      have hatan : Filter.Tendsto (fun ω : ℝ => Real.arctan (ω / c)) Filter.atTop (nhds (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
      have hmul := hatan.const_mul c
      convert hmul using 1
      congr 1; dsimp only [c]; ring
    simpa [F] using hterm1.add hterm2
  have hF_zero_val : F 0 = 0 := by simp [F]
  have hF_cont0 : ContinuousWithinAt F (Set.Ici 0) 0 := by
    rw [continuousWithinAt_Ioi_iff_Ici.symm, ContinuousWithinAt, hF_zero_val]
    exact hF_0
  have hnonneg : ∀ ω ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 / 2 : ℝ) * Real.log (1 + c ^ 2 / ω ^ 2) := by
    intro ω hω
    have : 1 ≤ 1 + c ^ 2 / ω ^ 2 := by linarith [show 0 ≤ c ^ 2 / ω ^ 2 by positivity]
    exact mul_nonneg (by norm_num) (Real.log_nonneg this)
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hF_cont0 hF_deriv hnonneg hF_inf
  rw [hF_zero_val, sub_zero] at hint
  exact hint

-- Helper: product of nonnegative real numbers is monotone
private lemma t08_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgt : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hgt hft (le_trans hfa hga)

-- Helper: Schur complement induction for complex Hermitian PosDef Hadamard inequality
private lemma t08_posDef_hadamard :
    ∀ (M : ℕ) (A : Matrix (Fin M) (Fin M) ℂ),
      A.PosDef →
      (∀ k : Fin M, 0 < (A k k).re ∧ (A k k).im = 0) ∧
      0 < A.det.re ∧ A.det.im = 0 ∧
      A.det.re ≤ ∏ k : Fin M, (A k k).re ∧
      ((∃ i j : Fin M, i ≠ j ∧ A i j ≠ 0) → A.det.re < ∏ k : Fin M, (A k k).re) := by
  intro M
  induction M with
  | zero =>
    intro A _
    refine ⟨fun k => k.elim0, by simp, by simp, by simp, fun ⟨i, _⟩ => i.elim0⟩
  | succ M ih =>
    intro A hA
    have hAherm : A.IsHermitian := hA.1
    have hA_dot : ∀ x : Fin (M + 1) → ℂ, x ≠ 0 → 0 < star x ⬝ᵥ A.mulVec x :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2
    have hdiag : ∀ k : Fin (M + 1), 0 < (A k k).re ∧ (A k k).im = 0 := by
      intro k
      have hpos : 0 < star (Pi.single k (1 : ℂ)) ⬝ᵥ A.mulVec (Pi.single k (1 : ℂ)) :=
        hA_dot (Pi.single k 1) (by intro h; have := congrFun h k; simp at this)
      have hdot : star (Pi.single k (1 : ℂ)) ⬝ᵥ A.mulVec (Pi.single k (1 : ℂ)) = A k k := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hdot] at hpos
      exact ⟨(Complex.lt_def.mp hpos).1, (Complex.lt_def.mp hpos).2.symm⟩
    set a₀ : ℂ := A 0 0
    have ha₀_re : 0 < a₀.re := (hdiag 0).1
    have ha₀_im : a₀.im = 0 := (hdiag 0).2
    have ha₀_eq : a₀ = (a₀.re : ℂ) := Complex.ext rfl ha₀_im
    have ha₀_ne : a₀ ≠ 0 := by intro h0; rw [h0] at ha₀_re; simp at ha₀_re
    let v : Fin M → ℂ := fun i => A i.succ 0
    have hA_sym : ∀ i j : Fin (M + 1), A j i = starRingEnd ℂ (A i j) := by
      intro i j
      have := congrFun (congrFun hAherm j) i
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
    let S : Matrix (Fin M) (Fin M) ℂ :=
      Matrix.of fun i j => A i.succ j.succ - a₀⁻¹ * (v i * starRingEnd ℂ (v j))
    have hS_herm : S.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, S, Matrix.of_apply, star_sub, star_mul, star_inv₀,
        Complex.star_def]
      have ha_conj : starRingEnd ℂ a₀ = a₀ := by rw [ha₀_eq, Complex.conj_ofReal]
      rw [ha_conj, hA_sym i.succ j.succ]
      simp only [starRingEnd_self_apply]
      ring
    have hS_pos : S.PosDef := by
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hS_herm, fun y hy => ?_⟩
      let x₀ : ℂ := -(a₀⁻¹ * ∑ j : Fin M, starRingEnd ℂ (v j) * y j)
      let x : Fin (M + 1) → ℂ := Fin.cons x₀ y
      have hx_ne : x ≠ 0 := by
        intro h0; apply hy; funext i
        have := congrFun h0 i.succ
        simpa [x] using this
      have hAx := hA_dot x hx_ne
      have hquad_eq : star x ⬝ᵥ A.mulVec x = star y ⬝ᵥ S.mulVec y := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        rw [Fin.sum_univ_succ]
        have hrow0 : ∑ j : Fin (M + 1), A 0 j * x j = 0 := by
          rw [Fin.sum_univ_succ]
          simp only [x, Fin.cons_zero, Fin.cons_succ]
          have hA0 : ∀ j : Fin M, A 0 j.succ = starRingEnd ℂ (v j) := fun j => hA_sym j.succ 0
          simp_rw [hA0]
          dsimp only [x₀, a₀]
          rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ ha₀_ne, one_mul, neg_add_cancel]
        rw [hrow0, mul_zero, zero_add]
        have hrows : ∀ i : Fin M,
            star (x i.succ) * ∑ j : Fin (M + 1), A i.succ j * x j =
            star (y i) * ∑ j : Fin M, S i j * y j := by
          intro i
          rw [Fin.sum_univ_succ]
          simp only [x, Fin.cons_zero, Fin.cons_succ]
          congr 1
          dsimp only [S, Matrix.of_apply, x₀, v]
          simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          ring
        simp_rw [hrows]
      rwa [← hquad_eq]
    have hdet_eq : A.det = a₀ * S.det := by
      let U : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := Matrix.of fun i j =>
        if i = j then 1
        else if i = 0 then -(a₀⁻¹ * A 0 j)
        else 0
      have hU_det : U.det = 1 := by
        have htri : U.BlockTriangular id := by
          intro i j hij
          dsimp only [U, Matrix.of_apply]
          have hne : i ≠ j := ne_of_gt hij
          have hi0 : i ≠ 0 := by intro h; rw [h] at hij; exact Nat.not_lt_zero _ hij
          simp [hne, hi0]
        rw [Matrix.det_of_isUpperTriangular htri]
        refine Finset.prod_eq_one fun i _ => by simp [U]
      let M_AU : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
        Matrix.of fun i j =>
          Fin.cases (Fin.cases a₀ (fun _ => 0) j)
            (fun i' => Fin.cases (A i'.succ 0) (fun j' => S i' j') j) i
      have hAU_eq : A * U = M_AU := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp [U, M_AU, a₀]
          · simp only [M_AU, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
            rw [Finset.sum_eq_single j']
            · have hne0 : (0 : Fin (M + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
              simp [U, hne0, a₀, mul_neg, ← mul_assoc, mul_inv_cancel₀ ha₀_ne]
            · intro k _ hk; simp [U, Fin.succ_ne_zero, Fin.succ_inj.ne.mpr hk]
            · intro h; exact absurd (Finset.mem_univ j') h
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [M_AU, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
            have h0 : ∑ k : Fin M, A i'.succ k.succ * U k.succ 0 = 0 :=
              Finset.sum_eq_zero fun k _ => by simp [U, Fin.succ_ne_zero]
            rw [h0, add_zero]
            simp [U]
          · simp only [M_AU, Matrix.of_apply, Fin.cases_succ]
            rw [Finset.sum_eq_single j']
            · have hne0 : (0 : Fin (M + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
              simp only [U, Matrix.of_apply, hne0, ↓reduceIte, mul_one, S, v]
              rw [hA_sym j'.succ 0]
              ring
            · intro k _ hk; simp [U, Fin.succ_ne_zero, Fin.succ_inj.ne.mpr hk]
            · intro h; exact absurd (Finset.mem_univ j') h
      have hdet_AU : (A * U).det = a₀ * S.det := by
        rw [hAU_eq, Matrix.det_succ_row_zero]
        rw [Finset.sum_eq_single 0]
        · simp only [M_AU, Matrix.of_apply, Fin.cases_zero, Fin.val_zero, pow_zero, one_mul]
          have hsub : M_AU.submatrix Fin.succ (Fin.succAbove 0) = S := by
            ext i j; simp [M_AU, Matrix.submatrix_apply, Fin.succAbove_zero]
          rw [hsub]
        · intro j _ hj
          refine Fin.cases (fun h => absurd rfl h) (fun j' _ => by simp [M_AU]) j hj
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [Matrix.det_mul, hU_det, mul_one] at hdet_AU
      exact hdet_AU
    obtain ⟨hS_diag, hS_det_pos, hS_det_im, hS_had, hS_strict⟩ := ih S hS_pos
    have hdet_re : A.det.re = a₀.re * S.det.re := by
      rw [hdet_eq, ha₀_eq, Complex.re_ofReal_mul]
      simp only [Complex.ofReal_re]
    have hdet_im : A.det.im = 0 := by
      rw [hdet_eq, ha₀_eq, Complex.im_ofReal_mul, hS_det_im, mul_zero]
    have hS_diag_le : ∀ i : Fin M, (S i i).re ≤ (A i.succ i.succ).re := by
      intro i
      have heq : (S i i).re = (A i.succ i.succ).re - Complex.normSq (v i) / a₀.re := by
        dsimp only [S, Matrix.of_apply]
        rw [Complex.sub_re, ha₀_eq, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
          Complex.mul_conj, Complex.ofReal_re, div_eq_inv_mul]
        simp
      rw [heq]
      have hnn : 0 ≤ Complex.normSq (v i) / a₀.re :=
        div_nonneg (Complex.normSq_nonneg _) (le_of_lt ha₀_re)
      linarith only [hnn]
    have hprod_le : ∏ i : Fin M, (S i i).re ≤ ∏ i : Fin M, (A i.succ i.succ).re :=
      t08_prod_le_prod Finset.univ _ _ (fun i _ => le_of_lt (hS_diag i).1) (fun i _ => hS_diag_le i)
    refine ⟨hdiag, by rw [hdet_re]; exact mul_pos ha₀_re hS_det_pos, hdet_im, ?_, ?_⟩
    · rw [hdet_re, Fin.prod_univ_succ]
      exact mul_le_mul_of_nonneg_left (le_trans hS_had hprod_le) (le_of_lt ha₀_re)
    · rintro ⟨i, j, hij, hAij⟩
      rw [hdet_re, Fin.prod_univ_succ]
      apply mul_lt_mul_of_pos_left _ ha₀_re
      by_cases hv0 : ∃ k : Fin M, v k ≠ 0
      · rcases hv0 with ⟨k, hvk⟩
        apply lt_of_le_of_lt hS_had
        have hlt_k : (S k k).re < (A k.succ k.succ).re := by
          have heq : (S k k).re = (A k.succ k.succ).re - Complex.normSq (v k) / a₀.re := by
            dsimp only [S, Matrix.of_apply]
            rw [Complex.sub_re, ha₀_eq, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
              Complex.mul_conj, Complex.ofReal_re, div_eq_inv_mul]
            simp
          rw [heq]
          have hpos : 0 < Complex.normSq (v k) / a₀.re :=
            div_pos (Complex.normSq_pos.mpr hvk) ha₀_re
          linarith only [hpos]
        rw [← Finset.mul_prod_erase Finset.univ (fun i => (S i i).re) (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ (fun i => (A i.succ i.succ).re) (Finset.mem_univ k)]
        have hrest_le : ∏ i ∈ Finset.univ.erase k, (S i i).re ≤
            ∏ i ∈ Finset.univ.erase k, (A i.succ i.succ).re :=
          t08_prod_le_prod (Finset.univ.erase k) _ _
            (fun i _ => le_of_lt (hS_diag i).1) (fun i _ => hS_diag_le i)
        have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase k, (S i i).re :=
          Finset.prod_pos fun i _ => (hS_diag i).1
        have hAk_pos : 0 < (A k.succ k.succ).re := (hdiag k.succ).1
        calc (S k k).re * ∏ i ∈ Finset.univ.erase k, (S i i).re
            < (A k.succ k.succ).re * ∏ i ∈ Finset.univ.erase k, (S i i).re :=
              mul_lt_mul_of_pos_right hlt_k hrest_pos
          _ ≤ (A k.succ k.succ).re * ∏ i ∈ Finset.univ.erase k, (A i.succ i.succ).re :=
              mul_le_mul_of_nonneg_left hrest_le (le_of_lt hAk_pos)
      · push Not at hv0
        have hS_eq_B : ∀ r c : Fin M, S r c = A r.succ c.succ := fun r c => by
          simp [S, hv0 r]
        have hex_S : ∃ r c : Fin M, r ≠ c ∧ S r c ≠ 0 := by
          revert hij hAij
          refine Fin.cases ?_ (fun i' => ?_) i
          · refine Fin.cases (fun h _ => absurd rfl h) (fun j' _ hA0j => ?_) j
            have h0 : A 0 j'.succ = starRingEnd ℂ (v j') := hA_sym j'.succ 0
            rw [h0, hv0 j', map_zero] at hA0j
            exact absurd rfl hA0j
          · refine Fin.cases (fun _ hAi0 => absurd (hv0 i') hAi0) (fun j' hij' hAij' => ?_) j
            exact ⟨i', j', fun h => hij' (congrArg Fin.succ h), by rwa [hS_eq_B]⟩
        have hlt := hS_strict hex_S
        have hpeq : ∏ r : Fin M, (S r r).re = ∏ r : Fin M, (A r.succ r.succ).re :=
          Finset.prod_congr rfl fun r _ => by rw [hS_eq_B r r]
        rwa [hpeq] at hlt

theorem t08_bode_fano_corollaries_and_prescribed_pulse_supremum :
    StrictConvexOn ℝ (Set.Ico (0 : ℝ) 1) (fun p => -Real.log (1 - p)) ∧
    (∀ (N : ℕ) (α T : ℝ) (p : Fin N → ℝ) (w : Fin N → ℝ → ℝ) (η : ℝ → ℝ),
      0 < α → 0 < T →
      (∀ j, 0 ≤ p j ∧ p j < 1) →
      (∑ j : Fin N, -Real.log (1 - p j)) ≤ 2 * α * T →
      (∀ ω, η (-ω) = η ω) →
      (∀ j, MeasureTheory.Integrable (w j)) →
      (∀ j ω, 0 ≤ w j ω) →
      (∀ ω, (∑ j : Fin N, w j ω) ≤ 1) →
      (∀ ω, η ω = ∑ j : Fin N, w j ω * p j) →
      (∀ j, (∫ ω : ℝ, w j ω) = 2 * Real.pi / T) →
      MeasureTheory.Integrable (fun ω => -Real.log (1 - η ω)) →
      (∫ ω in Set.Ioi (0 : ℝ), -(1 / 2 : ℝ) * Real.log (1 - η ω)) ≤ Real.pi * α) ∧
    (∀ (α : ℝ), 0 < α →
      (∫ ω in Set.Ioi (0 : ℝ),
        -(1 / 2 : ℝ) * Real.log (1 - 4 * α ^ 2 / (4 * α ^ 2 + ω ^ 2))) = Real.pi * α) ∧
    (∀ (M : ℕ) (G : Matrix (Fin M) (Fin M) ℂ),
      G.PosSemidef → ((1 : Matrix (Fin M) (Fin M) ℂ) - G).PosDef →
      (∀ k : Fin M, 0 ≤ (G k k).re ∧ (G k k).re < 1) ∧
      (∑ k : Fin M, -Real.log (1 - (G k k).re)) ≤
        -Real.log (((1 : Matrix (Fin M) (Fin M) ℂ) - G).det).re ∧
      ((∃ i j : Fin M, i ≠ j ∧ G i j ≠ 0) →
        (∑ k : Fin M, -Real.log (1 - (G k k).re)) <
          -Real.log (((1 : Matrix (Fin M) (Fin M) ℂ) - G).det).re)) ∧
    (∀ (α T : ℝ) (f y : ℝ → ℝ),
      0 < α → 0 < T → ContinuousOn f (Set.Icc 0 T) → ContinuousOn y (Set.Icc 0 T) →
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        y t ^ 2 / (2 * α) ≤ ∫ u in (0 : ℝ)..t, (f u ^ 2 - y u ^ 2)) →
      (∫ u in (0 : ℝ)..T, y u ^ 2) ≤
        ∫ u in (0 : ℝ)..T, (1 - Real.exp (-(2 * α * (T - u)))) * f u ^ 2) ∧
    (∀ (α T : ℝ) (f : ℝ → ℝ) (ε : ℝ),
      0 < α → 0 < T → 0 < ε → ContinuousOn f (Set.Icc 0 T) →
      ∃ (q z : ℝ → ℝ),
        ContinuousOn q (Set.Icc 0 T) ∧ ContinuousOn z (Set.Icc 0 T) ∧
        z 0 = 0 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          HasDerivAt z (-((α + q t ^ 2 / 2) * z t) + q t * f t) t) ∧
        (∫ u in (0 : ℝ)..T, (1 - Real.exp (-(2 * α * (T - u)))) * f u ^ 2) - ε ≤
          ∫ t in (0 : ℝ)..T, (Real.sqrt (2 * α) * z t) ^ 2) := by
  refine ⟨t08_strictConvex_neg_log, t08_scalar_bode_fano, t08_lti_saturation, ?_, ?_, ?_⟩
  · -- Part 4: Multi-harmonic Gram Hadamard domination
    intro M G hG h1mG
    set A : Matrix (Fin M) (Fin M) ℂ := 1 - G
    obtain ⟨hA_diag, hA_det_pos, _, hA_had, hA_strict⟩ := t08_posDef_hadamard M A h1mG
    have hdiag_G : ∀ k : Fin M, 0 ≤ (G k k).re ∧ (G k k).re < 1 := by
      intro k
      have hG_nn : 0 ≤ star (Pi.single k (1 : ℂ)) ⬝ᵥ G.mulVec (Pi.single k (1 : ℂ)) :=
        hG.dotProduct_mulVec_nonneg (Pi.single k 1)
      have hdot : star (Pi.single k (1 : ℂ)) ⬝ᵥ G.mulVec (Pi.single k (1 : ℂ)) = G k k := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hdot] at hG_nn
      have hre_nn : 0 ≤ (G k k).re := (Complex.le_def.mp hG_nn).1
      have hA_kk : (A k k).re = 1 - (G k k).re := by simp [A]
      have hre_lt1 : (G k k).re < 1 := by linarith only [(hA_diag k).1, hA_kk]
      exact ⟨hre_nn, hre_lt1⟩
    have hsum_log : ∑ k : Fin M, -Real.log (1 - (G k k).re) =
        -Real.log (∏ k : Fin M, (A k k).re) := by
      rw [Real.log_prod (fun k _ => ne_of_gt (hA_diag k).1), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by simp [A]
    refine ⟨hdiag_G, ?_, ?_⟩
    · rw [hsum_log]
      linarith [Real.log_le_log hA_det_pos hA_had]
    · rintro ⟨i, j, hij, hGij⟩
      rw [hsum_log]
      have hAij : A i j ≠ 0 := by simp [A, Matrix.one_apply_ne hij, hGij]
      linarith [Real.log_lt_log hA_det_pos (hA_strict ⟨i, j, hij, hAij⟩)]
  · -- Part 5: Prescribed-real-pulse Gronwall upper bound
    intro α T f y hα hT hf_cont hy_cont hstor
    let fext : ℝ → ℝ := fun u => f (max 0 (min T u))
    let yext : ℝ → ℝ := fun u => y (max 0 (min T u))
    have hclamp : ∀ u : ℝ, max 0 (min T u) ∈ Set.Icc (0 : ℝ) T := fun u =>
      ⟨le_max_left _ _, max_le (le_of_lt hT) (min_le_left _ _)⟩
    have hfext_cont : Continuous fext :=
      hf_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp
    have hyext_cont : Continuous yext :=
      hy_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp
    have hfext_eq : ∀ u ∈ Set.Icc (0 : ℝ) T, fext u = f u := fun u hu => by
      dsimp only [fext]; rw [min_eq_right hu.2, max_eq_right hu.1]
    have hyext_eq : ∀ u ∈ Set.Icc (0 : ℝ) T, yext u = y u := fun u hu => by
      dsimp only [yext]; rw [min_eq_right hu.2, max_eq_right hu.1]
    let E : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, (fext u ^ 2 - yext u ^ 2)
    let W : ℝ → ℝ := fun t => Real.exp (2 * α * t) * E t -
      ∫ u in (0 : ℝ)..t, Real.exp (2 * α * u) * fext u ^ 2
    have hW_deriv : ∀ t : ℝ,
        HasDerivAt W (Real.exp (2 * α * t) * (2 * α * E t - yext t ^ 2)) t := by
      intro t
      have hE_d : HasDerivAt E (fext t ^ 2 - yext t ^ 2) t :=
        intervalIntegral.integral_hasDerivAt_right
          (((hfext_cont.pow 2).sub (hyext_cont.pow 2)).intervalIntegrable 0 t)
          (((hfext_cont.pow 2).sub (hyext_cont.pow 2)).stronglyMeasurableAtFilter _ _)
          ((hfext_cont.pow 2).sub (hyext_cont.pow 2)).continuousAt
      have hexp_d : HasDerivAt (fun s => Real.exp (2 * α * s)) (Real.exp (2 * α * t) * (2 * α)) t := by
        have h1 : HasDerivAt (fun s => 2 * α * s) (2 * α) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * α)
        exact h1.exp
      have hI_cont : Continuous (fun u => Real.exp (2 * α * u) * fext u ^ 2) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hfext_cont.pow 2)
      have hI_d : HasDerivAt (fun s => ∫ u in (0 : ℝ)..s, Real.exp (2 * α * u) * fext u ^ 2)
          (Real.exp (2 * α * t) * fext t ^ 2) t :=
        intervalIntegral.integral_hasDerivAt_right (hI_cont.intervalIntegrable 0 t)
          (hI_cont.stronglyMeasurableAtFilter _ _) hI_cont.continuousAt
      convert (hexp_d.mul hE_d).sub hI_d using 1; ring
    have hW_mono : MonotoneOn W (Set.Icc 0 T) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      · exact fun t _ => (hW_deriv t).continuousAt.continuousWithinAt
      · exact fun t _ => (hW_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        have htIcc : t ∈ Set.Icc (0 : ℝ) T := interior_subset ht
        rw [(hW_deriv t).deriv]
        have hEt : E t = ∫ u in (0 : ℝ)..t, (f u ^ 2 - y u ^ 2) := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le htIcc.1] at hu
          have huT : u ∈ Set.Icc (0 : ℝ) T := ⟨hu.1, le_trans hu.2 htIcc.2⟩
          rw [hfext_eq u huT, hyext_eq u huT]
        have hst := hstor t htIcc
        rw [div_le_iff₀ (by linarith only [hα])] at hst
        rw [hEt, hyext_eq t htIcc]
        exact mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith only [hst])
    have hW0_le_WT := hW_mono ⟨le_rfl, le_of_lt hT⟩ ⟨le_of_lt hT, le_rfl⟩ (le_of_lt hT)
    have hW0 : W 0 = 0 := by simp [W, E]
    rw [hW0] at hW0_le_WT
    dsimp only [W, E] at hW0_le_WT
    have hET_lb : ∫ u in (0 : ℝ)..T, Real.exp (-(2 * α * (T - u))) * f u ^ 2 ≤
        ∫ u in (0 : ℝ)..T, (f u ^ 2 - y u ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hW0_le_WT (le_of_lt (Real.exp_pos (-(2 * α * T))))
      rw [mul_zero, mul_sub, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
        ← intervalIntegral.integral_const_mul] at hmul
      have h1 : (∫ u in (0 : ℝ)..T, Real.exp (-(2 * α * T)) * (Real.exp (2 * α * u) * fext u ^ 2)) =
          ∫ u in (0 : ℝ)..T, Real.exp (-(2 * α * (T - u))) * f u ^ 2 := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le (le_of_lt hT)] at hu
        rw [hfext_eq u hu, ← mul_assoc, ← Real.exp_add]
        congr 2; ring
      have h2 : (∫ u in (0 : ℝ)..T, (fext u ^ 2 - yext u ^ 2)) =
          ∫ u in (0 : ℝ)..T, (f u ^ 2 - y u ^ 2) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le (le_of_lt hT)] at hu
        rw [hfext_eq u hu, hyext_eq u hu]
      rw [h1, h2] at hmul
      linarith only [hmul]
    have hf2_int : IntervalIntegrable (fun u => f u ^ 2) MeasureTheory.volume 0 T :=
      (hf_cont.pow 2).intervalIntegrable_of_Icc (le_of_lt hT)
    have hy2_int : IntervalIntegrable (fun u => y u ^ 2) MeasureTheory.volume 0 T :=
      (hy_cont.pow 2).intervalIntegrable_of_Icc (le_of_lt hT)
    have hexpf_int : IntervalIntegrable (fun u => Real.exp (-(2 * α * (T - u))) * f u ^ 2)
        MeasureTheory.volume 0 T :=
      ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul (hf_cont.pow 2)).intervalIntegrable_of_Icc (le_of_lt hT)
    rw [intervalIntegral.integral_sub hf2_int hy2_int] at hET_lb
    have hgoal_eq : ∫ u in (0 : ℝ)..T, (1 - Real.exp (-(2 * α * (T - u)))) * f u ^ 2 =
        (∫ u in (0 : ℝ)..T, f u ^ 2) - ∫ u in (0 : ℝ)..T, Real.exp (-(2 * α * (T - u))) * f u ^ 2 := by
      rw [← intervalIntegral.integral_sub hf2_int hexpf_int]
      refine intervalIntegral.integral_congr fun u _ => by ring
    rw [hgoal_eq]
    linarith only [hET_lb]
  · -- Part 6: Regularized signed-transformer sharpness
    intro α T f ε hα hT hε hf_cont
    let fext : ℝ → ℝ := fun u => f (max 0 (min T u))
    have hclamp : ∀ u : ℝ, max 0 (min T u) ∈ Set.Icc (0 : ℝ) T := fun u =>
      ⟨le_max_left _ _, max_le (le_of_lt hT) (min_le_left _ _)⟩
    have hfext_cont : Continuous fext :=
      hf_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp
    have hfext_eq : ∀ u ∈ Set.Icc (0 : ℝ) T, fext u = f u := fun u hu => by
      dsimp only [fext]; rw [min_eq_right hu.2, max_eq_right hu.1]
    set If2 : ℝ := ∫ u in (0 : ℝ)..T, fext u ^ 2
    have hIf2_nn : 0 ≤ If2 :=
      intervalIntegral.integral_nonneg (le_of_lt hT) fun u _ => sq_nonneg _
    set M_Z : ℝ := Real.sqrt (1 + If2)
    have hMZ_pos : 0 < M_Z := Real.sqrt_pos.mpr (by linarith only [hIf2_nn])
    set δ : ℝ := min 1 (ε / (4 * α * T * M_Z + 1))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_err : 4 * α * T * M_Z * δ ≤ ε := by
      have hle : δ ≤ ε / (4 * α * T * M_Z + 1) := min_le_right _ _
      rw [le_div_iff₀ (by positivity : 0 < 4 * α * T * M_Z + 1)] at hle
      nlinarith only [hle, hδ_pos]
    let S : ℝ → ℝ := fun t => δ ^ 2 + ∫ u in (0 : ℝ)..t, Real.exp (2 * α * u) * fext u ^ 2
    let Z : ℝ → ℝ := fun t => Real.sqrt (Real.exp (-(2 * α * t)) * S t)
    have hS_pos : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < S t := by
      intro t ht
      have hnn : 0 ≤ ∫ u in (0 : ℝ)..t, Real.exp (2 * α * u) * fext u ^ 2 :=
        intervalIntegral.integral_nonneg ht.1 fun u _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _)
      dsimp only [S]; linarith [sq_pos_of_pos hδ_pos, hnn]
    have hS_cont : Continuous S :=
      continuous_const.add (intervalIntegral.continuous_primitive
        (fun a b => ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hfext_cont.pow 2)).intervalIntegrable a b) 0)
    have hZ_cont : Continuous Z :=
      Real.continuous_sqrt.comp ((Real.continuous_exp.comp (by fun_prop)).mul hS_cont)
    have hZ_pos : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < Z t := fun t ht =>
      Real.sqrt_pos.mpr (mul_pos (Real.exp_pos _) (hS_pos t ht))
    let q : ℝ → ℝ := fun t => fext t / Z t
    have hq_cont : ContinuousOn q (Set.Icc 0 T) :=
      hfext_cont.continuousOn.div hZ_cont.continuousOn fun t ht => ne_of_gt (hZ_pos t ht)
    -- Clamp q continuously on ℝ so integral_hasDerivAt_right works two-sided at 0 and T
    let qext : ℝ → ℝ := fun t => q (max 0 (min T t))
    have hqext_cont : Continuous qext :=
      hq_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp
    have hqext_eq : ∀ t ∈ Set.Icc (0 : ℝ) T, qext t = q t := fun t ht => by
      dsimp only [qext]; rw [min_eq_right ht.2, max_eq_right ht.1]
    let r : ℝ → ℝ := fun t => δ * Real.exp (-(∫ u in (0 : ℝ)..t, (α + qext u ^ 2 / 2)))
    let z : ℝ → ℝ := fun t => Z t - r t
    have hr_cont : Continuous r :=
      continuous_const.mul (Real.continuous_exp.comp (Continuous.neg
        (intervalIntegral.continuous_primitive
          (fun a b => (continuous_const.add ((hqext_cont.pow 2).div_const 2)).intervalIntegrable a b) 0)))
    have hz_cont : ContinuousOn z (Set.Icc 0 T) := (hZ_cont.sub hr_cont).continuousOn
    have hz0 : z 0 = 0 := by
      dsimp only [z, Z, S, r]
      simp [Real.sqrt_sq (le_of_lt hδ_pos)]
    have hZ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt Z (-((α + q t ^ 2 / 2) * Z t) + q t * f t) t := by
      intro t ht
      have hIt_cont : Continuous (fun u => Real.exp (2 * α * u) * fext u ^ 2) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hfext_cont.pow 2)
      have hS_d : HasDerivAt S (Real.exp (2 * α * t) * fext t ^ 2) t :=
        (intervalIntegral.integral_hasDerivAt_right (hIt_cont.intervalIntegrable 0 t)
          (hIt_cont.stronglyMeasurableAtFilter _ _) hIt_cont.continuousAt).const_add (δ ^ 2)
      have hexp_d : HasDerivAt (fun s => Real.exp (-(2 * α * s)))
          (Real.exp (-(2 * α * t)) * (-(2 * α))) t := by
        have h1 : HasDerivAt (fun s => -(2 * α * s)) (-(2 * α)) t := by
          convert (hasDerivAt_id t).const_mul (-(2 * α)) using 1
          · funext s; simp only [id]; ring
          · ring
        exact h1.exp
      have hprod_d : HasDerivAt (fun s => Real.exp (-(2 * α * s)) * S s)
          (-(2 * α) * (Real.exp (-(2 * α * t)) * S t) + fext t ^ 2) t := by
        convert hexp_d.mul hS_d using 1
        have hc : Real.exp (-(2 * α * t)) * Real.exp (2 * α * t) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        linear_combination -(fext t ^ 2) * hc
      have hsqrt_d := hprod_d.sqrt (ne_of_gt (mul_pos (Real.exp_pos _) (hS_pos t ht)))
      convert hsqrt_d using 1
      have hZsq : Z t ^ 2 = Real.exp (-(2 * α * t)) * S t :=
        Real.sq_sqrt (le_of_lt (mul_pos (Real.exp_pos _) (hS_pos t ht)))
      have hZne : Z t ≠ 0 := ne_of_gt (hZ_pos t ht)
      dsimp only [q]
      rw [hfext_eq t ht, ← hZsq, Real.sqrt_sq (le_of_lt (hZ_pos t ht))]
      field_simp [hZne]
      ring
    have hr_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt r (-((α + q t ^ 2 / 2) * r t)) t := by
      intro t ht
      have hI_cont : Continuous (fun u => α + qext u ^ 2 / 2) :=
        continuous_const.add ((hqext_cont.pow 2).div_const 2)
      have hI_d : HasDerivAt (fun s => -(∫ u in (0 : ℝ)..s, (α + qext u ^ 2 / 2)))
          (-(α + qext t ^ 2 / 2)) t :=
        (intervalIntegral.integral_hasDerivAt_right (hI_cont.intervalIntegrable 0 t)
          (hI_cont.stronglyMeasurableAtFilter _ _) hI_cont.continuousAt).neg
      convert (hI_d.exp.const_mul δ) using 1
      rw [hqext_eq t ht]; dsimp only [r]; ring
    have hz_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt z (-((α + q t ^ 2 / 2) * z t) + q t * f t) t := by
      intro t ht
      convert (hZ_deriv t ht).sub (hr_deriv t ht) using 1
      dsimp only [z]; ring
    refine ⟨q, z, hq_cont, hz_cont, hz0, hz_deriv, ?_⟩
    -- Compute ∫_0^T 2α Z(t)^2 dt ≥ ∫_0^T (1 - exp(-2α(T-u))) f(u)^2 du
    have hZ_energy : ∫ u in (0 : ℝ)..T, (1 - Real.exp (-(2 * α * (T - u)))) * f u ^ 2 ≤
        ∫ t in (0 : ℝ)..T, 2 * α * Z t ^ 2 := by
      have hZ2_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
          HasDerivAt (fun s => Real.exp (-(2 * α * s)) * S s)
            (-(2 * α * Z t ^ 2) + fext t ^ 2) t := by
        intro t ht
        rw [Set.uIcc_of_le (le_of_lt hT)] at ht
        have hIt_cont : Continuous (fun u => Real.exp (2 * α * u) * fext u ^ 2) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hfext_cont.pow 2)
        have hS_d : HasDerivAt S (Real.exp (2 * α * t) * fext t ^ 2) t :=
          (intervalIntegral.integral_hasDerivAt_right (hIt_cont.intervalIntegrable 0 t)
            (hIt_cont.stronglyMeasurableAtFilter _ _) hIt_cont.continuousAt).const_add (δ ^ 2)
        have hexp_d : HasDerivAt (fun s => Real.exp (-(2 * α * s)))
            (Real.exp (-(2 * α * t)) * (-(2 * α))) t := by
          have h1 : HasDerivAt (fun s => -(2 * α * s)) (-(2 * α)) t := by
            convert (hasDerivAt_id t).const_mul (-(2 * α)) using 1
            · funext s; simp only [id]; ring
            · ring
          exact h1.exp
        convert hexp_d.mul hS_d using 1
        have hc : Real.exp (-(2 * α * t)) * Real.exp (2 * α * t) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hZsq : Z t ^ 2 = Real.exp (-(2 * α * t)) * S t :=
          Real.sq_sqrt (le_of_lt (mul_pos (Real.exp_pos _) (hS_pos t ht)))
        rw [hZsq]
        linear_combination -(fext t ^ 2) * hc
      have hZ2_cont : Continuous (fun x => -(2 * α * Z x ^ 2) + fext x ^ 2) := by
        have h1 : Continuous (fun x => 2 * α * Z x ^ 2) := continuous_const.mul (hZ_cont.pow 2)
        exact h1.neg.add (hfext_cont.pow 2)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hZ2_deriv
        (hZ2_cont.intervalIntegrable 0 T)
      have hneg_int : IntervalIntegrable (fun x => -(2 * α * Z x ^ 2)) MeasureTheory.volume 0 T :=
        ((continuous_const.mul (hZ_cont.pow 2)).neg).intervalIntegrable 0 T
      have hf2ext_int : IntervalIntegrable (fun x => fext x ^ 2) MeasureTheory.volume 0 T :=
        (hfext_cont.pow 2).intervalIntegrable 0 T
      rw [intervalIntegral.integral_add hneg_int hf2ext_int,
        intervalIntegral.integral_neg] at hftc
      have hS0 : Real.exp (-(2 * α * 0)) * S 0 = δ ^ 2 := by simp [S]
      have hST : Real.exp (-(2 * α * T)) * S T =
          δ ^ 2 * Real.exp (-(2 * α * T)) +
            ∫ u in (0 : ℝ)..T, Real.exp (-(2 * α * (T - u))) * f u ^ 2 := by
        dsimp only [S]
        rw [mul_add, ← intervalIntegral.integral_const_mul]
        congr 1
        · ring
        · refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le (le_of_lt hT)] at hu
          rw [hfext_eq u hu, ← mul_assoc, ← Real.exp_add]
          congr 2; ring
      have hf2_eq : ∫ u in (0 : ℝ)..T, fext u ^ 2 = ∫ u in (0 : ℝ)..T, f u ^ 2 :=
        intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le (le_of_lt hT)] at hu; rw [hfext_eq u hu]
      have hf2_int : IntervalIntegrable (fun u => f u ^ 2) MeasureTheory.volume 0 T :=
        (hf_cont.pow 2).intervalIntegrable_of_Icc (le_of_lt hT)
      have hexpf_int : IntervalIntegrable (fun u => Real.exp (-(2 * α * (T - u))) * f u ^ 2)
          MeasureTheory.volume 0 T :=
        ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul (hf_cont.pow 2)).intervalIntegrable_of_Icc (le_of_lt hT)
      have htarget : ∫ u in (0 : ℝ)..T, (1 - Real.exp (-(2 * α * (T - u)))) * f u ^ 2 =
          (∫ u in (0 : ℝ)..T, f u ^ 2) - ∫ u in (0 : ℝ)..T, Real.exp (-(2 * α * (T - u))) * f u ^ 2 := by
        rw [← intervalIntegral.integral_sub hf2_int hexpf_int]
        refine intervalIntegral.integral_congr fun u _ => by ring
      have hexp1 : Real.exp (-(2 * α * T)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hα, hT])
      have hδdiff : 0 ≤ δ ^ 2 - δ ^ 2 * Real.exp (-(2 * α * T)) := by
        nlinarith only [hexp1, sq_nonneg δ]
      rw [hS0, hST, hf2_eq] at hftc
      linarith only [hftc, htarget, hδdiff]
    -- Bound Z(t) ≤ M_Z and 0 ≤ r(t) ≤ δ on [0, T]
    have hZ_le_MZ : ∀ t ∈ Set.Icc (0 : ℝ) T, Z t ≤ M_Z := by
      intro t ht
      apply Real.sqrt_le_sqrt
      have hexp_le1 : Real.exp (-(2 * α * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hα, ht.1])
      have h1 : Real.exp (-(2 * α * t)) * δ ^ 2 ≤ 1 := by
        have hδ2 : δ ^ 2 ≤ 1 := by nlinarith only [hδ_pos, hδ_le1]
        nlinarith only [hexp_le1, hδ2, Real.exp_pos (-(2 * α * t))]
      have h2 : Real.exp (-(2 * α * t)) * ∫ u in (0 : ℝ)..t, Real.exp (2 * α * u) * fext u ^ 2 ≤ If2 := by
        rw [← intervalIntegral.integral_const_mul]
        have hsub : ∫ u in (0 : ℝ)..t, Real.exp (-(2 * α * t)) * (Real.exp (2 * α * u) * fext u ^ 2) ≤
            ∫ u in (0 : ℝ)..t, fext u ^ 2 := by
          refine intervalIntegral.integral_mono_on ht.1
            ((continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hfext_cont.pow 2))).intervalIntegrable 0 t)
            ((hfext_cont.pow 2).intervalIntegrable 0 t) fun u hu => ?_
          rw [← mul_assoc, ← Real.exp_add]
          have he1 : Real.exp (-(2 * α * t) + 2 * α * u) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith only [hα, hu.2])
          exact mul_le_of_le_one_left (sq_nonneg _) he1
        have htot : ∫ u in (0 : ℝ)..t, fext u ^ 2 ≤ ∫ u in (0 : ℝ)..T, fext u ^ 2 := by
          have hadd : (∫ u in (0 : ℝ)..t, fext u ^ 2) + ∫ u in t..T, fext u ^ 2 =
              ∫ u in (0 : ℝ)..T, fext u ^ 2 :=
            intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
              ((hfext_cont.pow 2).intervalIntegrable 0 t) ((hfext_cont.pow 2).intervalIntegrable t T)
          have hrest : 0 ≤ ∫ u in t..T, fext u ^ 2 :=
            intervalIntegral.integral_nonneg ht.2 fun u _ => sq_nonneg _
          linarith only [hadd, hrest]
        exact le_trans hsub htot
      dsimp only [S]
      rw [mul_add]
      linarith only [h1, h2]
    have hr_le_δ : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ r t ∧ r t ≤ δ := by
      intro t ht
      have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..t, (α + qext u ^ 2 / 2) :=
        intervalIntegral.integral_nonneg ht.1 fun u _ => by positivity
      have hexp1 : Real.exp (-(∫ u in (0 : ℝ)..t, (α + qext u ^ 2 / 2))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith only [hint_nn])
      dsimp only [r]
      exact ⟨mul_nonneg (le_of_lt hδ_pos) (le_of_lt (Real.exp_pos _)),
        mul_le_of_le_one_right (le_of_lt hδ_pos) hexp1⟩
    have hpt_diff : ∀ t ∈ Set.Icc (0 : ℝ) T,
        2 * α * Z t ^ 2 - 4 * α * M_Z * δ ≤ (Real.sqrt (2 * α) * z t) ^ 2 := by
      intro t ht
      have hsq2 : Real.sqrt (2 * α) ^ 2 = 2 * α := Real.sq_sqrt (by linarith only [hα])
      rw [mul_pow, hsq2]
      have hZle := hZ_le_MZ t ht
      have ⟨hr0, hrδ⟩ := hr_le_δ t ht
      have h1 : Z t * r t ≤ M_Z * δ := mul_le_mul hZle hrδ hr0 (le_of_lt hMZ_pos)
      dsimp only [z]
      nlinarith only [h1, hα, sq_nonneg (r t)]
    have hZ2a_int : IntervalIntegrable (fun t => 2 * α * Z t ^ 2) MeasureTheory.volume 0 T :=
      (continuous_const.mul (hZ_cont.pow 2)).intervalIntegrable 0 T
    have hc_int : IntervalIntegrable (fun _ : ℝ => 4 * α * M_Z * δ) MeasureTheory.volume 0 T :=
      intervalIntegrable_const
    have hint_diff : (∫ t in (0 : ℝ)..T, (2 * α * Z t ^ 2 - 4 * α * M_Z * δ)) ≤
        ∫ t in (0 : ℝ)..T, (Real.sqrt (2 * α) * z t) ^ 2 :=
      intervalIntegral.integral_mono_on (le_of_lt hT)
        (hZ2a_int.sub hc_int)
        (((continuousOn_const.mul hz_cont).pow 2).intervalIntegrable_of_Icc (le_of_lt hT))
        hpt_diff
    rw [intervalIntegral.integral_sub hZ2a_int hc_int,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_diff
    have hconst_eq : T * (4 * α * M_Z * δ) = 4 * α * T * M_Z * δ := by ring
    linarith only [hZ_energy, hint_diff, hconst_eq, hδ_err]

end CausalLimits
