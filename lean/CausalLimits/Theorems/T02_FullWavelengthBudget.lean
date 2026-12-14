-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CausalLimits.Core.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace CausalLimits

open MeasureTheory Set Filter

private lemma lorentzian_shift_ratio (u j : ℝ) :
    lorentzianB (u + j) / lorentzianB u ≤ (1 + |j|) ^ 2 := by
  unfold lorentzianB
  have h1 : 0 < 1 + (u + j) ^ 2 := by positivity
  have h2 : 0 < 1 + u ^ 2 := by positivity
  rw [div_eq_mul_inv, inv_inv, ← div_eq_inv_mul, div_le_iff₀ h1]
  have habs : |u| ≤ |u + j| + |j| := by
    have := abs_add_le (u + j) (-j)
    simpa [add_neg_cancel_right] using this
  have hsq_u : u ^ 2 ≤ (|u + j| + |j|) ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg u) habs 2
  have hsq1 : |u + j| ^ 2 = (u + j) ^ 2 := sq_abs (u + j)
  have hsq2 : |j| ^ 2 = j ^ 2 := sq_abs j
  have hamgm : 2 * |j| * |u + j| ≤ |j| * (1 + (u + j) ^ 2) := by
    have h0 : 0 ≤ |j| * (1 - |u + j|) ^ 2 := mul_nonneg (abs_nonneg j) (sq_nonneg _)
    nlinarith [hsq1]
  nlinarith [abs_nonneg j, sq_nonneg (u + j), mul_nonneg (abs_nonneg j) (sq_nonneg (u + j))]

private lemma neumann_path_sum (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    HasSum (fun n : ℕ => 2 * c ^ (n + 1) * ((n + 2 : ℝ) ^ 2))
      (2 * (4 * c - 3 * c ^ 2 + c ^ 3) / (1 - c) ^ 3) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  have h1c : (1 - c) ≠ 0 := by linarith
  -- Exact closed form for partial sum ∑_{n < N} 2 * c^(n+1) * (n+2)^2
  have hpart : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, 2 * c ^ (n + 1) * ((n + 2 : ℝ) ^ 2)) =
        2 * (4 * c - 3 * c ^ 2 + c ^ 3) / (1 - c) ^ 3 -
        2 * c ^ (N + 1) *
          (((N : ℝ) + 2) ^ 2 * (1 - c) ^ 2 + (2 * (N : ℝ) + 4) * c * (1 - c) +
            (1 + c) * c) / (1 - c) ^ 3 := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.sum_range_zero, Nat.cast_zero, zero_add, mul_zero, pow_one]
      field_simp [h1c]
      ring
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have hpow : c ^ (N + 1 + 1) = c ^ (N + 1) * c := by ring
      rw [hpow]
      field_simp [h1c]
      ring
  simp_rw [hpart]
  have hrem_zero : Tendsto (fun N : ℕ =>
      2 * c ^ (N + 1) *
        (((N : ℝ) + 2) ^ 2 * (1 - c) ^ 2 + (2 * (N : ℝ) + 4) * c * (1 - c) +
          (1 + c) * c) / (1 - c) ^ 3) atTop (nhds 0) := by
    have h0 : Tendsto (fun N : ℕ => (N : ℝ) ^ 0 * c ^ N) atTop (nhds 0) := by
      simpa using tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ 1 * c ^ N) atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 1 hc0 hc1
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * c ^ N) atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 2 hc0 hc1
    set A2 : ℝ := 2 * c * (1 - c) ^ 2 / (1 - c) ^ 3
    set A1 : ℝ := 2 * c * (4 * (1 - c) ^ 2 + 2 * c * (1 - c)) / (1 - c) ^ 3
    set A0 : ℝ := 2 * c * (4 * (1 - c) ^ 2 + 4 * c * (1 - c) + (1 + c) * c) / (1 - c) ^ 3
    have hlin : (fun N : ℕ =>
        2 * c ^ (N + 1) *
          (((N : ℝ) + 2) ^ 2 * (1 - c) ^ 2 + (2 * (N : ℝ) + 4) * c * (1 - c) +
            (1 + c) * c) / (1 - c) ^ 3) =
        fun N : ℕ => A2 * ((N : ℝ) ^ 2 * c ^ N) + A1 * ((N : ℝ) ^ 1 * c ^ N) +
          A0 * ((N : ℝ) ^ 0 * c ^ N) := by
      ext N
      simp only [A2, A1, A0, pow_zero, pow_one, one_mul]
      have hpow : c ^ (N + 1) = c * c ^ N := by ring
      rw [hpow]
      field_simp [h1c]
      ring
    rw [hlin]
    simpa using ((h2.const_mul A2).add (h1.const_mul A1)).add (h0.const_mul A0)
  simpa using tendsto_const_nhds.sub hrem_zero

private lemma neumann_at_003 :
    2 * (4 * (3 / 100 : ℝ) - 3 * (3 / 100 : ℝ) ^ 2 + (3 / 100 : ℝ) ^ 3) /
      (1 - (3 / 100 : ℝ)) ^ 3 < 27 / 100 := by
  norm_num

private lemma quad_product_bound_t02 (a φ : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    (∏ r ∈ Finset.range 4, |1 + a * Real.cos (φ + (r : ℝ) * (Real.pi / 2))|) ≤
      (1 - a ^ 2 / 2) ^ 2 := by
  have hcos1 : Real.cos (φ + Real.pi / 2) = -Real.sin φ := Real.cos_add_pi_div_two φ
  have hcos2 : Real.cos (φ + 2 * (Real.pi / 2)) = -Real.cos φ := by
    have : φ + 2 * (Real.pi / 2) = φ + Real.pi := by ring
    rw [this, Real.cos_add_pi]
  have hcos3 : Real.cos (φ + 3 * (Real.pi / 2)) = Real.sin φ := by
    have : φ + 3 * (Real.pi / 2) = (φ + Real.pi) + Real.pi / 2 := by ring
    rw [this, Real.cos_add_pi_div_two, Real.sin_add_pi, neg_neg]
  have h0 : 0 < 1 + a * Real.cos φ := by nlinarith [Real.neg_one_le_cos φ]
  have h1 : 0 < 1 - a * Real.sin φ := by nlinarith [Real.sin_le_one φ]
  have h2 : 0 < 1 - a * Real.cos φ := by nlinarith [Real.cos_le_one φ]
  have h3 : 0 < 1 + a * Real.sin φ := by nlinarith [Real.neg_one_le_sin φ]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_zero]
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, Nat.cast_ofNat, one_mul,
    hcos1, hcos2, hcos3]
  rw [abs_of_pos h0, show 1 + a * -Real.sin φ = 1 - a * Real.sin φ by ring, abs_of_pos h1,
      show 1 + a * -Real.cos φ = 1 - a * Real.cos φ by ring, abs_of_pos h2, abs_of_pos h3]
  have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hsin2 : Real.sin (2 * φ) = 2 * Real.sin φ * Real.cos φ := Real.sin_two_mul φ
  have hid : (1 + a * Real.cos φ) * (1 - a * Real.sin φ) *
      (1 - a * Real.cos φ) * (1 + a * Real.sin φ) =
      1 - a ^ 2 + a ^ 4 / 4 * Real.sin (2 * φ) ^ 2 := by
    rw [hsin2]
    linear_combination -a ^ 2 * hsc
  rw [hid]
  have hsin_le : Real.sin (2 * φ) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_le_one (2 * φ), Real.neg_one_le_sin (2 * φ)]
  nlinarith [pow_nonneg ha0.le 4]

private lemma quad_integral_Ioo (δ φ : ℝ) (hδ : 0 < δ) :
    -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) / (4 * δ) ≤
      ∫ u in Ioo δ (2 * δ),
        (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)|) / u ^ 2 := by
  let pt : ℕ → ℝ := fun k => δ / (1 - (k : ℝ) / 8)
  have hpt_pos : ∀ k ≤ 4, 0 < pt k := by
    intro k hk
    have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast hk
    exact div_pos hδ (by linarith)
  have hpt_mono : ∀ k < 4, pt k < pt (k + 1) := by
    intro k hk
    have hk' : (k : ℝ) < 4 := by exact_mod_cast hk
    have hd1 : 0 < 1 - (k : ℝ) / 8 := by linarith
    have hd2 : 0 < 1 - ((k + 1 : ℕ) : ℝ) / 8 := by push_cast; linarith
    simp only [pt]
    rw [div_lt_div_iff₀ hd1 hd2]
    push_cast; nlinarith
  have hsub_eval : ∀ k < 4,
      ∫ u in (pt k)..(pt (k + 1)),
        (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)|) / u ^ 2 =
        (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + (k : ℝ) * (Real.pi / 2))|) / (8 * δ) := by
    intro k hk
    have hlt := hpt_mono k hk
    have hconst : EqOn
        (fun u => (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)|) / u ^ 2)
        (fun u => (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + (k : ℝ) * (Real.pi / 2))|) / u ^ 2)
        (Ioo (pt k) (pt (k + 1))) := by
      intro u hu
      have hu_pos : 0 < u := lt_trans (hpt_pos k (le_of_lt hk)) hu.1
      have hk' : (k : ℝ) < 4 := by exact_mod_cast hk
      have hd1 : 0 < 1 - (k : ℝ) / 8 := by linarith
      have hd2 : 0 < 1 - ((k + 1 : ℕ) : ℝ) / 8 := by push_cast; linarith
      have hlo : (k : ℝ) < 8 * (1 - δ / u) := by
        have h1 : δ / u < 1 - (k : ℝ) / 8 := by
          rw [div_lt_iff₀ hu_pos]
          have := (div_lt_iff₀ hd1).mp hu.1
          linarith
        linarith
      have hhi : 8 * (1 - δ / u) < ((k + 1 : ℕ) : ℝ) := by
        have h1 : 1 - ((k + 1 : ℕ) : ℝ) / 8 < δ / u := by
          rw [lt_div_iff₀ hu_pos]
          have := (lt_div_iff₀ hd2).mp hu.2
          linarith
        push_cast at h1 ⊢; linarith
      have hfl : Int.floor (8 * (1 - δ / u)) = (k : ℤ) := by
        rw [Int.floor_eq_iff]
        exact ⟨le_of_lt (by exact_mod_cast hlo), by exact_mod_cast hhi⟩
      simp only [filledBandBeta, hfl, Int.cast_natCast]
    have hcongr : ∫ u in (pt k)..(pt (k + 1)),
          (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)|) / u ^ 2 =
        ∫ u in (pt k)..(pt (k + 1)),
          (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + (k : ℝ) * (Real.pi / 2))|) / u ^ 2 := by
      rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
          ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioo hconst
    rw [hcongr]
    set C : ℝ := -Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + (k : ℝ) * (Real.pi / 2))|
    have hftc : ∫ u in (pt k)..(pt (k + 1)), C / u ^ 2 = (-C / pt (k + 1)) - (-C / pt k) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -C / u) ?_ ?_
      · intro u hu
        rw [Set.uIcc_of_le hlt.le] at hu
        have hune : u ≠ 0 := ne_of_gt (lt_of_lt_of_le (hpt_pos k (le_of_lt hk)) hu.1)
        have hd := (hasDerivAt_inv hune).const_mul (-C)
        have hfun : (fun s : ℝ => -C * s⁻¹) = fun s : ℝ => -C / s := by
          ext s; rw [div_eq_mul_inv]
        rw [hfun] at hd
        convert hd using 1
        field_simp [hune]
      · exact (continuousOn_const.div (continuousOn_id.pow 2)
          (fun u hu => ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le (hpt_pos k (le_of_lt hk)) hu.1)))).intervalIntegrable_of_Icc hlt.le
    rw [hftc]
    simp only [pt]
    have hδne : δ ≠ 0 := ne_of_gt hδ
    push_cast
    field_simp [hδne]
    ring
  -- Integrability on each subinterval
  have hint_sub : ∀ k < 4, IntervalIntegrable
      (fun u => (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)|) / u ^ 2)
      volume (pt k) (pt (k + 1)) := by
    intro k hk
    have hlt := hpt_mono k hk
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le]
    have hconst_int : IntegrableOn
        (fun u => (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + (k : ℝ) * (Real.pi / 2))|) / u ^ 2)
        (Ioo (pt k) (pt (k + 1))) :=
      (continuousOn_const.div (continuousOn_id.pow 2)
        (fun u hu => ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le (hpt_pos k (le_of_lt hk)) hu.1)))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    refine hconst_int.congr_fun ?_ measurableSet_Ioo
    intro u hu
    have hu_pos : 0 < u := lt_trans (hpt_pos k (le_of_lt hk)) hu.1
    have hk' : (k : ℝ) < 4 := by exact_mod_cast hk
    have hd1 : 0 < 1 - (k : ℝ) / 8 := by linarith
    have hd2 : 0 < 1 - ((k + 1 : ℕ) : ℝ) / 8 := by push_cast; linarith
    have hlo : (k : ℝ) < 8 * (1 - δ / u) := by
      have h1 : δ / u < 1 - (k : ℝ) / 8 := by
        rw [div_lt_iff₀ hu_pos]; linarith [(div_lt_iff₀ hd1).mp hu.1]
      linarith
    have hhi : 8 * (1 - δ / u) < ((k + 1 : ℕ) : ℝ) := by
      have h1 : 1 - ((k + 1 : ℕ) : ℝ) / 8 < δ / u := by
        rw [lt_div_iff₀ hu_pos]; linarith [(lt_div_iff₀ hd2).mp hu.2]
      push_cast at h1 ⊢; linarith
    have hfl : Int.floor (8 * (1 - δ / u)) = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨le_of_lt (by exact_mod_cast hlo), by exact_mod_cast hhi⟩
    simp only [filledBandBeta, hfl, Int.cast_natCast]
  have hpt0 : pt 0 = δ := by simp [pt]
  have hpt4 : pt 4 = 2 * δ := by simp [pt]; ring
  have hsplit : ∫ u in Ioo δ (2 * δ),
        (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)|) / u ^ 2 =
      ∑ k ∈ Finset.range 4,
        (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + (k : ℝ) * (Real.pi / 2))|) / (8 * δ) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith : δ ≤ 2 * δ)]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := pt) (n := 4)
      (f := fun u => (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)|) / u ^ 2)
      (fun k hk => hint_sub k hk)
    rw [hpt0, hpt4] at hadj
    rw [← hadj]
    exact Finset.sum_congr rfl (fun k hk => hsub_eval k (Finset.mem_range.mp hk))
  rw [hsplit, ← Finset.sum_div, Finset.sum_neg_distrib]
  have hne : ∀ k ∈ Finset.range 4, |1 + (4 / 5 : ℝ) * Real.cos (φ + (k : ℝ) * (Real.pi / 2))| ≠ 0 := by
    intro k _
    have hpos : 0 < 1 + (4 / 5 : ℝ) * Real.cos (φ + (k : ℝ) * (Real.pi / 2)) := by
      linarith [Real.neg_one_le_cos (φ + (k : ℝ) * (Real.pi / 2))]
    exact ne_of_gt (abs_pos.mpr (ne_of_gt hpos))
  rw [← Real.log_prod hne]
  have hprod_pos : 0 < ∏ k ∈ Finset.range 4,
      |1 + (4 / 5 : ℝ) * Real.cos (φ + (k : ℝ) * (Real.pi / 2))| :=
    Finset.prod_pos (fun k hk => abs_pos.mpr (abs_ne_zero.mp (hne k hk)))
  have hprod_le := quad_product_bound_t02 (4 / 5) φ (by norm_num) (by norm_num)
  have hlog_le := Real.log_le_log hprod_pos hprod_le
  rw [Real.log_pow] at hlog_le
  push_cast at hlog_le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma full_wavelength_integral_lb (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 10000)
    (data : FullWavelengthPulseData δ) (φ : ℝ) :
    appendixALowerBound δ ≤
      ∫ u in Ioi (0 : ℝ), Real.log (1 / ‖data.gammaEff φ u‖) / u ^ 2 := by
  set F : ℝ → ℝ := fun u => Real.log (1 / ‖data.gammaEff φ u‖) / u ^ 2
  have hF_int : IntegrableOn F (Ioi 0) := data.gamma_integrable φ
  have h2δ_lt : 2 * δ < 1 / 4 := by linarith
  -- Partition Ioi 0 into Ioo 0 δ ∪ Ioo δ (2δ) ∪ Ioo (2δ) (1/4) ∪ Ici (1/4) (up to 3 null points)
  have hsplit_all : ∫ u in Ioi (0 : ℝ), F u =
      (∫ u in Ioo 0 δ, F u) + (∫ u in Ioo δ (2 * δ), F u) +
      (∫ u in Ioo (2 * δ) (1 / 4 : ℝ), F u) + (∫ u in Ici (1 / 4 : ℝ), F u) := by
    have h1 : Ioi (0 : ℝ) =ᵐ[volume] (Ioo 0 δ ∪ Ioo δ (2 * δ) ∪ Ioo (2 * δ) (1 / 4 : ℝ) ∪ Ici (1 / 4 : ℝ)) := by
      have hdiff : (Ioi (0 : ℝ) \ (Ioo 0 δ ∪ Ioo δ (2 * δ) ∪ Ioo (2 * δ) (1 / 4 : ℝ) ∪ Ici (1 / 4 : ℝ))) ⊆
          ({δ, 2 * δ} : Set ℝ) := by
        intro u ⟨hu0, hunot⟩
        simp only [mem_union, mem_Ioo, mem_Ici, not_or, not_and, not_lt, not_le] at hunot
        rcases hunot with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        by_cases hlt1 : u < δ
        · exact False.elim (not_lt_of_ge (h1 hu0) hlt1)
        · by_cases heq1 : u = δ
          · left; exact heq1
          · have hgt1 : δ < u := lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm heq1)
            by_cases hlt2 : u < 2 * δ
            · exact False.elim (not_lt_of_ge (h2 hgt1) hlt2)
            · by_cases heq2 : u = 2 * δ
              · right; exact heq2
              · have hgt2 : 2 * δ < u := lt_of_le_of_ne (not_lt.mp hlt2) (Ne.symm heq2)
                exact False.elim (not_lt_of_ge (h3 hgt2) h4)
      have hsub : (Ioo 0 δ ∪ Ioo δ (2 * δ) ∪ Ioo (2 * δ) (1 / 4 : ℝ) ∪ Ici (1 / 4 : ℝ)) ⊆ Ioi (0 : ℝ) := by
        intro u hu
        rcases hu with ((hu | hu) | hu) | hu
        · exact hu.1
        · exact lt_trans hδ hu.1
        · exact lt_trans (by linarith) hu.1
        · exact lt_of_lt_of_le (by norm_num) hu
      have hnull : volume ({δ, 2 * δ} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
      refine ae_iff.mpr (measure_mono_null ?_ hnull)
      intro u hu
      have hne : ¬ (u ∈ Ioi (0 : ℝ) ↔ u ∈ Ioo 0 δ ∪ Ioo δ (2 * δ) ∪ Ioo (2 * δ) (1 / 4 : ℝ) ∪ Ici (1 / 4 : ℝ)) :=
        fun hiff => hu (propext hiff)
      have hmem : u ∈ Ioi (0 : ℝ) ∧ u ∉ (Ioo 0 δ ∪ Ioo δ (2 * δ) ∪ Ioo (2 * δ) (1 / 4 : ℝ) ∪ Ici (1 / 4 : ℝ)) := by
        by_contra hc
        apply hne
        constructor
        · intro ha; by_contra hb; exact hc ⟨ha, hb⟩
        · intro hb; exact hsub hb
      exact hdiff hmem
    rw [setIntegral_congr_set h1]
    have hint1 : IntegrableOn F (Ioo 0 δ) := hF_int.mono_set (fun u hu => hu.1)
    have hint2 : IntegrableOn F (Ioo δ (2 * δ)) := hF_int.mono_set (fun u hu => lt_trans hδ hu.1)
    have hint3 : IntegrableOn F (Ioo (2 * δ) (1 / 4 : ℝ)) :=
      hF_int.mono_set (fun u hu => lt_trans (by linarith) hu.1)
    have hint4 : IntegrableOn F (Ici (1 / 4 : ℝ)) :=
      hF_int.mono_set (fun u hu => lt_of_lt_of_le (by norm_num) hu)
    have hd12 : Disjoint (Ioo 0 δ) (Ioo δ (2 * δ)) :=
      Set.disjoint_left.mpr (fun u h1 h2 => not_lt_of_gt h1.2 h2.1)
    have hd12_3 : Disjoint (Ioo 0 δ ∪ Ioo δ (2 * δ)) (Ioo (2 * δ) (1 / 4 : ℝ)) :=
      Set.disjoint_left.mpr (fun u h1 h2 => by rcases h1 with h1 | h1 <;> linarith [h1.2, h2.1])
    have hd123_4 : Disjoint (Ioo 0 δ ∪ Ioo δ (2 * δ) ∪ Ioo (2 * δ) (1 / 4 : ℝ)) (Ici (1 / 4 : ℝ)) :=
      Set.disjoint_left.mpr (fun u h1 h2 => by
        rcases h1 with (h1 | h1) | h1 <;> linarith [h1.2, mem_Ici.mp h2])
    rw [setIntegral_union hd123_4 measurableSet_Ici ((hint1.union hint2).union hint3) hint4,
        setIntegral_union hd12_3 measurableSet_Ioo (hint1.union hint2) hint3,
        setIntegral_union hd12 measurableSet_Ioo hint1 hint2]
  -- Bound 1: subband (0, δ)
  have hb1 : -3 * δ ≤ ∫ u in Ioo 0 δ, F u := by
    have hpt : ∀ u ∈ Ioo (0 : ℝ) δ, (-3 : ℝ) ≤ F u := by
      intro u hu
      have hne : ‖data.gammaEff φ u‖ ≠ 0 := norm_ne_zero_iff.mpr (data.gamma_ne_zero φ u hu.1)
      have hlog : Real.log (1 / ‖data.gammaEff φ u‖) = -Real.log ‖data.gammaEff φ u‖ := by
        rw [one_div, Real.log_inv]
      simp only [F, hlog]
      have hsub := data.subband_bound φ u hu
      have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu.1
      rw [le_div_iff₀ hu2]
      linarith
    have hmono := setIntegral_mono_on
      (integrableOn_const (by simp [Real.volume_Ioo]))
      (hF_int.mono_set (fun u hu => hu.1)) measurableSet_Ioo hpt
    have hconst : ∫ _u in Ioo (0 : ℝ) δ, (-3 : ℝ) = -3 * δ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    linarith
  -- Bound 2: mainband (δ, 2δ)
  have hb2 : -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) / (4 * δ) - 250 * Real.log 2 - 24 ≤
      ∫ u in Ioo δ (2 * δ), F u := by
    set Q : ℝ → ℝ := fun u =>
      (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)|) / u ^ 2
    set E_out : ℝ → ℝ := fun u => 250 / u
    set E_in : ℝ → ℝ := Set.indicator data.strips (fun u => 3 / u ^ 2)
    have hpt : ∀ u ∈ Ioo δ (2 * δ), Q u - E_out u - E_in u ≤ F u := by
      intro u hu
      have hu_pos : 0 < u := lt_trans hδ hu.1
      have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu_pos
      have hlog : Real.log (1 / ‖data.gammaEff φ u‖) = -Real.log ‖data.gammaEff φ u‖ := by
        rw [one_div, Real.log_inv]
      simp only [F, Q, E_out, E_in, hlog]
      by_cases hs : u ∈ data.strips
      · rw [Set.indicator_of_mem hs]
        have hbd := data.mainband_on_strips φ u hu hs
        have h1 : (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)| - 3) / u ^ 2 ≤
            -Real.log ‖data.gammaEff φ u‖ / u ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) hu2.le
        have h2 : 0 ≤ 250 / u := by positivity
        have hsub : (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)| - 3) / u ^ 2 =
            (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)|) / u ^ 2 - 3 / u ^ 2 := by
          ring
        linarith
      · rw [Set.indicator_of_notMem hs]
        have hbd := data.mainband_outside_strips φ u hu hs
        have h1 : (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)| - 250 * u) / u ^ 2 ≤
            -Real.log ‖data.gammaEff φ u‖ / u ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) hu2.le
        have hsub : (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)| - 250 * u) / u ^ 2 =
            (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)|) / u ^ 2 - 250 / u := by
          field_simp [ne_of_gt hu_pos]
        linarith
    -- Integrability of Q, E_out, E_in on Ioo δ (2δ)
    have hQ_int : IntegrableOn Q (Ioo δ (2 * δ)) := by
      have hmeas_beta : Measurable (filledBandBeta δ) := by
        unfold filledBandBeta
        exact (measurable_from_top.comp (Int.floor_mono.measurable.comp
          (measurable_const.mul (measurable_const.sub (measurable_const.div measurable_id))))).mul_const _
      have hmeas_Q : Measurable Q :=
        ((Real.measurable_log.comp (continuous_abs.measurable.comp
          (measurable_const.add (measurable_const.mul
          (Real.continuous_cos.measurable.comp (measurable_const.add hmeas_beta)))))).neg).div
          (measurable_id.pow_const 2)
      refine (integrableOn_const (by simp [Real.volume_Ioo] : volume (Ioo δ (2 * δ)) ≠ ⊤)
        (C := Real.log 5 / δ ^ 2)).mono' hmeas_Q.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hlo : (1 / 5 : ℝ) ≤ 1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u) := by
        linarith [Real.neg_one_le_cos (φ + filledBandBeta δ u)]
      have hhi : 1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u) ≤ 9 / 5 := by
        linarith [Real.cos_le_one (φ + filledBandBeta δ u)]
      have hpos : 0 < 1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u) := by linarith
      simp only [Q, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hpos,
        abs_of_pos (sq_pos_of_pos (lt_trans hδ hu.1))]
      have hlog_le : |Real.log (1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u))| ≤ Real.log 5 := by
        rw [abs_le]
        constructor
        · calc -Real.log 5 = Real.log (1 / 5) := by rw [one_div, Real.log_inv]
            _ ≤ Real.log (1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)) :=
              Real.log_le_log (by norm_num) hlo
        · exact Real.log_le_log hpos (by linarith)
      have hu2 : δ ^ 2 ≤ u ^ 2 := sq_le_sq' (by linarith [hu.1]) hu.1.le
      calc |Real.log (1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u))| / u ^ 2
          ≤ Real.log 5 / u ^ 2 := div_le_div_of_nonneg_right hlog_le (sq_nonneg u)
        _ ≤ Real.log 5 / δ ^ 2 :=
          div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (sq_pos_of_pos hδ) hu2
    have hEout_int : IntegrableOn E_out (Ioo δ (2 * δ)) :=
      (continuousOn_const.div continuousOn_id
        (fun u hu => ne_of_gt (lt_of_lt_of_le hδ hu.1))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hEin_int : IntegrableOn E_in (Ioo δ (2 * δ)) :=
      ((continuousOn_const.div (continuousOn_id.pow 2)
        (fun u hu => ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le hδ hu.1)))).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self).indicator data.strips_measurable
    have hmono : ∫ u in Ioo δ (2 * δ), (Q u - E_out u - E_in u) ≤ ∫ u in Ioo δ (2 * δ), F u :=
      setIntegral_mono_on ((hQ_int.sub hEout_int).sub hEin_int)
        (hF_int.mono_set (fun u hu => lt_trans hδ hu.1)) measurableSet_Ioo hpt
    have hsplit_int : ∫ u in Ioo δ (2 * δ), (Q u - E_out u - E_in u) =
        (∫ u in Ioo δ (2 * δ), Q u) - (∫ u in Ioo δ (2 * δ), E_out u) -
        ∫ u in Ioo δ (2 * δ), E_in u := by
      have h1 := integral_sub (hQ_int.sub hEout_int) hEin_int
      have h2 := integral_sub hQ_int hEout_int
      simpa [Pi.sub_apply] using h1.trans (congrArg (· - _) h2)
    have hQ_lb := quad_integral_Ioo δ φ hδ
    have hEout_val : ∫ u in Ioo δ (2 * δ), E_out u = 250 * Real.log 2 := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith : δ ≤ 2 * δ)]
      have hftc : ∫ u in δ..(2 * δ), 250 / u = 250 * Real.log (2 * δ) - 250 * Real.log δ := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => 250 * Real.log u) ?_ ?_
        · intro u hu
          rw [Set.uIcc_of_le (by linarith : δ ≤ 2 * δ)] at hu
          have hune : u ≠ 0 := ne_of_gt (lt_of_lt_of_le hδ hu.1)
          have hd := (Real.hasDerivAt_log hune).const_mul 250
          convert hd using 1; ring
        · exact (continuousOn_const.div continuousOn_id
            (fun u hu => ne_of_gt (lt_of_lt_of_le hδ hu.1))).intervalIntegrable_of_Icc (by linarith)
      rw [hftc, Real.log_mul (by norm_num) (ne_of_gt hδ)]
      ring
    have hEin_ub : ∫ u in Ioo δ (2 * δ), E_in u ≤ 24 := by
      have h1 : ∫ u in Ioo δ (2 * δ), E_in u = ∫ u in (Ioo δ (2 * δ) ∩ data.strips), (3 / u ^ 2) := by
        simp only [E_in]
        rw [setIntegral_indicator data.strips_measurable]
      rw [h1]
      have hsub : Ioo δ (2 * δ) ∩ data.strips ⊆ data.strips := Set.inter_subset_right
      have hstrips_int : IntegrableOn (fun u : ℝ => 3 / u ^ 2) data.strips :=
        ((continuousOn_const.div (continuousOn_id.pow 2)
          (fun u hu => ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le hδ hu.1)))).integrableOn_Icc).mono_set
          data.strips_subset
      have h2 : ∫ u in (Ioo δ (2 * δ) ∩ data.strips), (3 / u ^ 2) ≤ ∫ u in data.strips, (3 / u ^ 2) :=
        setIntegral_mono_set hstrips_int
          (ae_restrict_of_forall_mem data.strips_measurable (fun u _ => by positivity))
          (Eventually.of_forall hsub)
      have h3 : ∫ u in data.strips, (3 / u ^ 2) = 3 * ∫ u in data.strips, (1 / u ^ 2) := by
        have heq : (fun u : ℝ => 3 / u ^ 2) = fun u : ℝ => 3 * (1 / u ^ 2) := by ext u; ring
        rw [heq, integral_const_mul]
      linarith [data.strips_measure]
    linarith
  -- Bound 3: midband (2δ, 1/4)
  have hb3 : -Real.log (1 / (8 * δ)) ≤ ∫ u in Ioo (2 * δ) (1 / 4 : ℝ), F u := by
    have hpt : ∀ u ∈ Ioo (2 * δ) (1 / 4 : ℝ), (-1 / u) ≤ F u := by
      intro u hu
      have hu_pos : 0 < u := lt_trans (by linarith) hu.1
      have hlog : Real.log (1 / ‖data.gammaEff φ u‖) = -Real.log ‖data.gammaEff φ u‖ := by
        rw [one_div, Real.log_inv]
      simp only [F, hlog]
      have hbd := data.midband_bound φ u hu
      have h1 : (-u) / u ^ 2 ≤ -Real.log ‖data.gammaEff φ u‖ / u ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg u)
      have heq : (-u) / u ^ 2 = -1 / u := by field_simp [ne_of_gt hu_pos]
      linarith
    have hint_neg : IntegrableOn (fun u : ℝ => -1 / u) (Ioo (2 * δ) (1 / 4 : ℝ)) :=
      (continuousOn_const.div continuousOn_id
        (fun u hu => ne_of_gt (lt_of_lt_of_le (by linarith) hu.1))).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hmono := setIntegral_mono_on hint_neg
      (hF_int.mono_set (fun u hu => lt_trans (by linarith) hu.1)) measurableSet_Ioo hpt
    have hval : ∫ u in Ioo (2 * δ) (1 / 4 : ℝ), (-1 / u) = -Real.log (1 / (8 * δ)) := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le h2δ_lt.le]
      have hftc : ∫ u in (2 * δ)..(1 / 4 : ℝ), (-1 / u) =
          (-Real.log (1 / 4 : ℝ)) - (-Real.log (2 * δ)) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -Real.log u) ?_ ?_
        · intro u hu
          rw [Set.uIcc_of_le h2δ_lt.le] at hu
          have hune : u ≠ 0 := ne_of_gt (lt_of_lt_of_le (by linarith) hu.1)
          have hd := (Real.hasDerivAt_log hune).fun_neg
          convert hd using 1; ring
        · exact (continuousOn_const.div continuousOn_id
            (fun u hu => ne_of_gt (lt_of_lt_of_le (by linarith) hu.1))).intervalIntegrable_of_Icc h2δ_lt.le
      rw [hftc]
      have hlog_eq : Real.log (1 / (8 * δ)) = Real.log (1 / 4 : ℝ) - Real.log (2 * δ) := by
        rw [← Real.log_div (by norm_num) (by positivity)]
        congr 1; field_simp [ne_of_gt hδ]; ring
      linarith
    linarith
  -- Bound 4: highband [1/4, ∞)
  have hb4 : -4 * Real.log (13 / 10) ≤ ∫ u in Ici (1 / 4 : ℝ), F u := by
    set C : ℝ := -Real.log (13 / 10)
    have hpt : ∀ u ∈ Ici (1 / 4 : ℝ), C / u ^ 2 ≤ F u := by
      intro u hu
      have hlog : Real.log (1 / ‖data.gammaEff φ u‖) = -Real.log ‖data.gammaEff φ u‖ := by
        rw [one_div, Real.log_inv]
      simp only [F, C, hlog]
      exact div_le_div_of_nonneg_right (by linarith [data.highband_bound φ u hu]) (sq_nonneg u)
    have hint_hi : IntegrableOn (fun u : ℝ => C / u ^ 2) (Ici (1 / 4 : ℝ)) := by
      have h1 : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Ioi (1 / 4 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
      have h2 : IntegrableOn (fun u : ℝ => C * u ^ (-2 : ℝ)) (Ioi (1 / 4 : ℝ)) := h1.const_mul C
      have h3 : IntegrableOn (fun u : ℝ => C / u ^ 2) (Ioi (1 / 4 : ℝ)) := by
        refine h2.congr_fun (fun u hu => ?_) measurableSet_Ioi
        have hu_pos : 0 < u := lt_trans (by norm_num) hu
        dsimp only
        rw [Real.rpow_neg hu_pos.le, Real.rpow_two, div_eq_mul_inv]
      exact h3.congr_set_ae Ioi_ae_eq_Ici.symm
    have hmono := setIntegral_mono_on hint_hi
      (hF_int.mono_set (fun u hu => lt_of_lt_of_le (by norm_num) hu)) measurableSet_Ici hpt
    have hval : ∫ u in Ici (1 / 4 : ℝ), C / u ^ 2 = 4 * C := by
      rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm]
      have hlim : Tendsto (fun M : ℝ => ∫ u in (1 / 4 : ℝ)..M, C / u ^ 2) atTop
          (nhds (∫ u in Ioi (1 / 4 : ℝ), C / u ^ 2)) :=
        intervalIntegral_tendsto_integral_Ioi (1 / 4 : ℝ)
          (hint_hi.congr_set_ae Ioi_ae_eq_Ici) tendsto_id
      have hlim2 : Tendsto (fun M : ℝ => ∫ u in (1 / 4 : ℝ)..M, C / u ^ 2) atTop (nhds (4 * C)) := by
        have hev : (fun M : ℝ => ∫ u in (1 / 4 : ℝ)..M, C / u ^ 2) =ᶠ[atTop]
            fun M : ℝ => 4 * C - C / M := by
          filter_upwards [eventually_gt_atTop (1 / 4 : ℝ)] with M hM
          have hftc : ∫ u in (1 / 4 : ℝ)..M, C / u ^ 2 = (-C / M) - (-C / (1 / 4 : ℝ)) := by
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -C / u) ?_ ?_
            · intro u hu
              rw [Set.uIcc_of_le hM.le] at hu
              have hune : u ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hu.1)
              have hd := (hasDerivAt_inv hune).const_mul (-C)
              have hfun : (fun s : ℝ => -C * s⁻¹) = fun s : ℝ => -C / s := by
                ext s; rw [div_eq_mul_inv]
              rw [hfun] at hd
              convert hd using 1; field_simp [hune]
            · exact (continuousOn_const.div (continuousOn_id.pow 2)
                (fun u hu => ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le (by norm_num) hu.1)))).intervalIntegrable_of_Icc hM.le
          rw [hftc]; ring
        rw [tendsto_congr' hev]
        have h0 : Tendsto (fun M : ℝ => C / M) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        simpa using tendsto_const_nhds.sub h0
      exact tendsto_nhds_unique hlim hlim2
    simp only [C] at hval
    linarith
  simp only [appendixALowerBound]
  linarith

-- Elementary Taylor lower bound: ln((1 + y) / (1 - y)) ≥ 2 (y + y^3/3 + y^5/5) for 0 ≤ y < 1
private lemma log_one_add_div_one_sub_ge (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    2 * (y + y ^ 3 / 3 + y ^ 5 / 5) ≤ Real.log ((1 + y) / (1 - y)) := by
  let g : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5)
  have hg_cont : ContinuousOn g (Icc 0 y) := by
    have h1 : ContinuousOn (fun t : ℝ => (1 + t) / (1 - t)) (Icc 0 y) :=
      (continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
        (fun t ht => by linarith [ht.2])
    have hlog : ContinuousOn (fun t : ℝ => Real.log ((1 + t) / (1 - t))) (Icc 0 y) :=
      h1.log (fun t ht => ne_of_gt (div_pos (by linarith [ht.1]) (by linarith [ht.2])))
    have hpoly : ContinuousOn (fun t : ℝ => 2 * (t + t ^ 3 / 3 + t ^ 5 / 5)) (Icc 0 y) :=
      by fun_prop
    exact hlog.sub hpoly
  have hg_deriv : ∀ t ∈ Ioo 0 y,
      HasDerivAt g (2 * t ^ 6 / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).log (ne_of_gt ht1)
      convert this using 1; ring
    have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).log (ne_of_gt ht2)
      convert this using 1; ring
    have hlog_eq : (fun s : ℝ => Real.log ((1 + s) / (1 - s))) =ᶠ[nhds t]
        fun s : ℝ => Real.log (1 + s) - Real.log (1 - s) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact Real.log_div (by linarith [hs.1]) (by linarith [hs.2])
    have hd_log : HasDerivAt (fun s : ℝ => Real.log ((1 + s) / (1 - s)))
        (1 / (1 + t) - (-1 / (1 - t))) t :=
      (hd1.fun_sub hd2).congr_of_eventuallyEq hlog_eq
    have hd_poly : HasDerivAt (fun s : ℝ => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5))
        (2 * (1 + t ^ 2 + t ^ 4)) t := by
      have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
        have := ((hasDerivAt_id' t).fun_pow 3).div_const 3
        convert this using 1; ring
      have h5 : HasDerivAt (fun s : ℝ => s ^ 5 / 5) (t ^ 4) t := by
        have := ((hasDerivAt_id' t).fun_pow 5).div_const 5
        convert this using 1; ring
      have hsum := ((hasDerivAt_id' t).fun_add h3).fun_add h5
      convert hsum.const_mul 2 using 1
    have hsub := hd_log.fun_sub hd_poly
    convert hsub using 1
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    field_simp [ne_of_gt ht1, ne_of_gt ht2, h1t2]
    ring
  have hmono : MonotoneOn g (Icc 0 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y) hg_cont ?_ ?_
    · intro t ht; rw [interior_Icc] at ht
      exact (hg_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hg_deriv t ht).deriv]
      exact div_nonneg (by positivity) (by nlinarith [ht.1, ht.2])
  have h0y := hmono (left_mem_Icc.mpr hy0) (right_mem_Icc.mpr hy0) hy0
  simp only [g, add_zero, sub_zero, div_one, Real.log_one, zero_pow (by norm_num : 3 ≠ 0),
    zero_pow (by norm_num : 5 ≠ 0), zero_div, mul_zero, sub_self] at h0y
  linarith

private lemma appendixA_tendsto_and_benchmarks :
    Tendsto appendixALowerBound (nhdsWithin 0 (Ioi 0)) atTop ∧
    153 * (Real.pi ^ 2 / 2) < appendixALowerBound (1 / 10000) ∧
    1911 * (Real.pi ^ 2 / 2) < appendixALowerBound (1 / 100000) := by
  have hlog_main : (38565 / 100000 : ℝ) < -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) := by
    have heq : -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) = Real.log ((1 + 4 / 21) / (1 - 4 / 21)) := by
      rw [← Real.log_inv]
      congr 1; norm_num
    rw [heq]
    have hge := log_one_add_div_one_sub_ge (4 / 21) (by norm_num) (by norm_num)
    linarith [show (38565 / 100000 : ℝ) < 2 * (4 / 21 + (4 / 21) ^ 3 / 3 + (4 / 21) ^ 5 / 5) by norm_num]
  have hlog2 : Real.log 2 < 69315 / 100000 := by linarith [Real.log_two_lt_d9]
  have hlog13 : Real.log (13 / 10 : ℝ) < 3 / 10 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 13 / 10 by norm_num)
    have hstrict : Real.log (13 / 10 : ℝ) < 13 / 10 - 1 := by
      exact Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
    linarith
  have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2 : Real.pi ^ 2 < (31416 / 10000 : ℝ) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · -- Tendsto appendixALowerBound (nhdsWithin 0 (Ioi 0)) atTop
    set C : ℝ := -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) / 4
    have hC_pos : 0 < C := by simp only [C]; linarith
    have hdom : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0),
        (C / 2) * δ⁻¹ - (250 * Real.log 2 + 24 + 3 + 4 * Real.log (13 / 10) +
          Real.log (1 / (8 * (C / 2))) + 1) ≤ appendixALowerBound δ := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 (C / 2) by positivity)] with δ hδ
      have hδ_pos : 0 < δ := hδ.1
      have hδ_lt1 : δ < 1 := lt_of_lt_of_le hδ.2 (min_le_left _ _)
      -- Use log(1 / (8 δ)) = log(1 / (8 * (C / 2))) + log((C / 2) / δ) ≤ log(1/(8*(C/2))) + (C/2)/δ
      have hlog_bd : Real.log (1 / (8 * δ)) ≤ Real.log (1 / (8 * (C / 2))) + (C / 2) * δ⁻¹ := by
        have hsplit : 1 / (8 * δ) = (1 / (8 * (C / 2))) * ((C / 2) * δ⁻¹) := by
          field_simp [ne_of_gt hδ_pos, ne_of_gt hC_pos]
        rw [hsplit, Real.log_mul (by positivity) (by positivity)]
        linarith [Real.log_le_sub_one_of_pos (show 0 < (C / 2) * δ⁻¹ by positivity)]
      have hCeq : -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) / (4 * δ) = C * δ⁻¹ := by
        simp only [C]; ring
      simp only [appendixALowerBound, hCeq]
      linarith
    have hinv_top : Tendsto (fun δ : ℝ => (C / 2) * δ⁻¹ -
        (250 * Real.log 2 + 24 + 3 + 4 * Real.log (13 / 10) +
          Real.log (1 / (8 * (C / 2))) + 1)) (nhdsWithin 0 (Ioi 0)) atTop := by
      exact (Filter.Tendsto.const_mul_atTop (half_pos hC_pos) tendsto_inv_nhdsGT_zero).atTop_add
        tendsto_const_nhds
    exact tendsto_atTop_mono' _ hdom hinv_top
  · -- δ = 1/10000: > 153 * (π^2 / 2)
    have hlog1250 : Real.log (1 / (8 * (1 / 10000 : ℝ))) < 11 * Real.log 2 := by
      have hlt : (1 / (8 * (1 / 10000 : ℝ))) < (2 : ℝ) ^ (11 : ℕ) := by norm_num
      calc Real.log (1 / (8 * (1 / 10000 : ℝ)))
          < Real.log ((2 : ℝ) ^ (11 : ℕ)) := Real.log_lt_log (by norm_num) hlt
        _ = 11 * Real.log 2 := by rw [Real.log_pow]; norm_num
    simp only [appendixALowerBound]
    have hmul : -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) / (4 * (1 / 10000 : ℝ)) =
        2500 * (-Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2)) := by ring
    rw [hmul]
    linarith
  · -- δ = 1/100000: > 1911 * (π^2 / 2)
    have hlog12500 : Real.log (1 / (8 * (1 / 100000 : ℝ))) < 14 * Real.log 2 := by
      have hlt : (1 / (8 * (1 / 100000 : ℝ))) < (2 : ℝ) ^ (14 : ℕ) := by norm_num
      calc Real.log (1 / (8 * (1 / 100000 : ℝ)))
          < Real.log ((2 : ℝ) ^ (14 : ℕ)) := Real.log_lt_log (by norm_num) hlt
        _ = 14 * Real.log 2 := by rw [Real.log_pow]; norm_num
    simp only [appendixALowerBound]
    have hmul : -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) / (4 * (1 / 100000 : ℝ)) =
        25000 * (-Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2)) := by ring
    rw [hmul]
    linarith

public theorem t02_full_wavelength_neumann_and_divergence_budget :
    (∀ (u j : ℝ), lorentzianB (u + j) / lorentzianB u ≤ (1 + |j|) ^ 2) ∧
    (∀ (c : ℝ), 0 ≤ c → c < 1 →
      HasSum (fun n : ℕ => 2 * c ^ (n + 1) * ((n + 2 : ℝ) ^ 2))
        (2 * (4 * c - 3 * c ^ 2 + c ^ 3) / (1 - c) ^ 3)) ∧
    (2 * (4 * (3 / 100 : ℝ) - 3 * (3 / 100 : ℝ) ^ 2 + (3 / 100 : ℝ) ^ 3) /
      (1 - (3 / 100 : ℝ)) ^ 3 < 27 / 100) ∧
    (∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 10000 →
      ∀ (data : FullWavelengthPulseData δ) (φ : ℝ),
        appendixALowerBound δ ≤
          ∫ u in Set.Ioi (0 : ℝ), Real.log (1 / ‖data.gammaEff φ u‖) / u ^ 2) ∧
    Filter.Tendsto appendixALowerBound (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
    153 * (Real.pi ^ 2 / 2) < appendixALowerBound (1 / 10000) ∧
    1911 * (Real.pi ^ 2 / 2) < appendixALowerBound (1 / 100000) :=
  ⟨lorentzian_shift_ratio, neumann_path_sum, neumann_at_003,
   full_wavelength_integral_lb,
   appendixA_tendsto_and_benchmarks.1,
   appendixA_tendsto_and_benchmarks.2.1,
   appendixA_tendsto_and_benchmarks.2.2⟩

end CausalLimits
