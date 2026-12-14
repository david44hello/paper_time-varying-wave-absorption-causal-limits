-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CausalLimits.Core.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace CausalLimits

open MeasureTheory Set

private lemma physical_cauchy_schwarz (d : ℝ) (B : ℝ → ℂ) (μ : ℝ → ℝ)
    (hd : 0 ≤ d) (hB : ContinuousOn B (Icc 0 d)) (hμ : ContinuousOn μ (Icc 0 d))
    (hμ_pos : ∀ z ∈ Icc (0 : ℝ) d, 0 < μ z) :
    ‖∫ z in (0 : ℝ)..d, B z‖ ^ 2 ≤
      (∫ z in (0 : ℝ)..d, μ z) * (∫ z in (0 : ℝ)..d, ‖B z‖ ^ 2 / μ z) := by
  have hIcc : Set.uIcc (0 : ℝ) d = Icc 0 d := Set.uIcc_of_le hd
  have hB_int : IntervalIntegrable B volume 0 d := hB.intervalIntegrable_of_Icc hd
  have hμ_int : IntervalIntegrable μ volume 0 d := hμ.intervalIntegrable_of_Icc hd
  have hBnorm_cont : ContinuousOn (fun z => ‖B z‖) (Icc 0 d) := hB.norm
  have hBnorm_int : IntervalIntegrable (fun z => ‖B z‖) volume 0 d :=
    hBnorm_cont.intervalIntegrable_of_Icc hd
  have hquot_cont : ContinuousOn (fun z => ‖B z‖ ^ 2 / μ z) (Icc 0 d) :=
    (hBnorm_cont.pow 2).div hμ (fun z hz => ne_of_gt (hμ_pos z hz))
  have hquot_int : IntervalIntegrable (fun z => ‖B z‖ ^ 2 / μ z) volume 0 d :=
    hquot_cont.intervalIntegrable_of_Icc hd
  have hnorm_le : ‖∫ z in (0 : ℝ)..d, B z‖ ≤ ∫ z in (0 : ℝ)..d, ‖B z‖ :=
    intervalIntegral.norm_integral_le_integral_norm hd
  have hnorm_nonneg : 0 ≤ ‖∫ z in (0 : ℝ)..d, B z‖ := norm_nonneg _
  suffices hsq : (∫ z in (0 : ℝ)..d, ‖B z‖) ^ 2 ≤
      (∫ z in (0 : ℝ)..d, μ z) * (∫ z in (0 : ℝ)..d, ‖B z‖ ^ 2 / μ z) by
    exact le_trans (pow_le_pow_left₀ hnorm_nonneg hnorm_le 2) hsq
  set I1 := ∫ z in (0 : ℝ)..d, μ z
  set I2 := ∫ z in (0 : ℝ)..d, ‖B z‖
  set I3 := ∫ z in (0 : ℝ)..d, ‖B z‖ ^ 2 / μ z
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * I1 - 2 * t * I2 + I3 := by
    intro t
    have hpt : ∀ z ∈ Icc (0 : ℝ) d,
        0 ≤ t ^ 2 * μ z - 2 * t * ‖B z‖ + ‖B z‖ ^ 2 / μ z := by
      intro z hz
      have hmz : 0 < μ z := hμ_pos z hz
      have hsq' : 0 ≤ (t * μ z - ‖B z‖) ^ 2 / μ z := div_nonneg (sq_nonneg _) hmz.le
      have heq : (t * μ z - ‖B z‖) ^ 2 / μ z =
          t ^ 2 * μ z - 2 * t * ‖B z‖ + ‖B z‖ ^ 2 / μ z := by
        field_simp [ne_of_gt hmz]
        ring
      linarith
    have hint_comb : ∫ z in (0 : ℝ)..d, (t ^ 2 * μ z - 2 * t * ‖B z‖ + ‖B z‖ ^ 2 / μ z) =
        t ^ 2 * I1 - 2 * t * I2 + I3 := by
      rw [intervalIntegral.integral_add
            ((hμ_int.const_mul (t ^ 2)).sub (hBnorm_int.const_mul (2 * t))) hquot_int,
          intervalIntegral.integral_sub (hμ_int.const_mul (t ^ 2)) (hBnorm_int.const_mul (2 * t)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [← hint_comb]
    exact intervalIntegral.integral_nonneg hd hpt
  have hI1_nonneg : 0 ≤ I1 :=
    intervalIntegral.integral_nonneg hd (fun z hz => (hμ_pos z hz).le)
  have hI3_nonneg : 0 ≤ I3 :=
    intervalIntegral.integral_nonneg hd (fun z hz => div_nonneg (sq_nonneg _) (hμ_pos z hz).le)
  by_cases hI1 : I1 = 0
  · have hI2_zero : I2 = 0 := by
      by_contra hne
      have h1 := hquad ((I3 + 1) / (2 * I2))
      rw [hI1] at h1
      have : 2 * ((I3 + 1) / (2 * I2)) * I2 = I3 + 1 := by field_simp [hne]
      linarith
    simp [hI1, hI2_zero]
  · have hI1_pos : 0 < I1 := lt_of_le_of_ne hI1_nonneg (Ne.symm hI1)
    have h1 := hquad (I2 / I1)
    have hcalc : (I2 / I1) ^ 2 * I1 - 2 * (I2 / I1) * I2 + I3 = (I1 * I3 - I2 ^ 2) / I1 := by
      field_simp [ne_of_gt hI1_pos]
      ring
    rw [hcalc, div_nonneg_iff] at h1
    rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

private lemma perspective_convexity {ι : Type} (s : Finset ι)
    (w : ι → ℝ) (v : ι → ℂ) (τ : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hwsum : ∑ i ∈ s, w i = 1) (hτ : ∀ i ∈ s, 0 < τ i) :
    ‖∑ i ∈ s, w i • v i‖ ^ 2 / (2 * ∑ i ∈ s, w i * τ i) ≤
      ∑ i ∈ s, w i * (‖v i‖ ^ 2 / (2 * τ i)) := by
  have hT_pos : 0 < ∑ i ∈ s, w i * τ i := by
    have hex : ∃ i ∈ s, 0 < w i := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i ∈ s, w i = 0 := Finset.sum_eq_zero (fun i hi => le_antisymm (hall i hi) (hw i hi))
      linarith
    rcases hex with ⟨i₀, hi₀, hw₀⟩
    exact Finset.sum_pos' (fun i hi => mul_nonneg (hw i hi) (hτ i hi).le)
      ⟨i₀, hi₀, mul_pos hw₀ (hτ i₀ hi₀)⟩
  have hnorm_sum : ‖∑ i ∈ s, w i • v i‖ ≤ ∑ i ∈ s, w i * ‖v i‖ := by
    calc ‖∑ i ∈ s, w i • v i‖
        ≤ ∑ i ∈ s, ‖w i • v i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, w i * ‖v i‖ := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hw i hi)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (w i * τ i))
    (fun i => Real.sqrt (w i / τ i) * ‖v i‖)
  have hprod : ∑ i ∈ s, Real.sqrt (w i * τ i) * (Real.sqrt (w i / τ i) * ‖v i‖) =
      ∑ i ∈ s, w i * ‖v i‖ := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hwi : 0 ≤ w i := hw i hi
    have hτi : 0 < τ i := hτ i hi
    rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg hwi hτi.le)]
    have : w i * τ i * (w i / τ i) = w i ^ 2 := by field_simp [ne_of_gt hτi]
    rw [this, Real.sqrt_sq hwi]
  have hsq1 : ∑ i ∈ s, Real.sqrt (w i * τ i) ^ 2 = ∑ i ∈ s, w i * τ i := by
    refine Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (mul_nonneg (hw i hi) (hτ i hi).le))
  have hsq2 : ∑ i ∈ s, (Real.sqrt (w i / τ i) * ‖v i‖) ^ 2 =
      ∑ i ∈ s, w i * (‖v i‖ ^ 2 / τ i) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hw i hi) (hτ i hi).le)]
    ring
  rw [hprod, hsq1, hsq2] at hcs
  have hsq_norm : ‖∑ i ∈ s, w i • v i‖ ^ 2 ≤
      (∑ i ∈ s, w i * τ i) * (∑ i ∈ s, w i * (‖v i‖ ^ 2 / τ i)) :=
    le_trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2) hcs
  have hrhs : ∑ i ∈ s, w i * (‖v i‖ ^ 2 / (2 * τ i)) =
      (∑ i ∈ s, w i * (‖v i‖ ^ 2 / τ i)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [hrhs, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

private lemma arrival_average_variance {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (w : ι → ℝ) (y : ι → E) (hwsum : ∑ i ∈ s, w i = 1) :
    let ybar := ∑ i ∈ s, w i • y i
    (∑ i ∈ s, w i * ‖y i‖ ^ 2) = ‖ybar‖ ^ 2 + ∑ i ∈ s, w i * ‖y i - ybar‖ ^ 2 := by
  intro ybar
  have hexp : ∑ i ∈ s, w i * ‖y i - ybar‖ ^ 2 =
      (∑ i ∈ s, w i * ‖y i‖ ^ 2) - 2 * ∑ i ∈ s, w i * @inner ℝ E _ (y i) ybar +
        (∑ i ∈ s, w i) * ‖ybar‖ ^ 2 := by
    have h1 : ∀ i ∈ s, w i * ‖y i - ybar‖ ^ 2 =
        w i * ‖y i‖ ^ 2 - 2 * (w i * @inner ℝ E _ (y i) ybar) + w i * ‖ybar‖ ^ 2 := by
      intro i _
      rw [norm_sub_sq_real]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
  have hcross : ∑ i ∈ s, w i * @inner ℝ E _ (y i) ybar = ‖ybar‖ ^ 2 := by
    have hlin : @inner ℝ E _ ybar ybar = ∑ i ∈ s, w i * @inner ℝ E _ (y i) ybar := by
      simp only [ybar, sum_inner, real_inner_smul_left]
    rw [← hlin, real_inner_self_eq_norm_sq]
  rw [hexp, hcross, hwsum]
  ring

private lemma cayley_re (r : ℂ) (hr : r ≠ -1) :
    ((1 - r) / (1 + r)).re = (1 - ‖r‖ ^ 2) / ‖1 + r‖ ^ 2 := by
  have h1r : (1 : ℂ) + r ≠ 0 := by
    intro h
    apply hr
    linear_combination h
  rw [Complex.div_re, Complex.normSq_eq_norm_sq]
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.sub_im, Complex.one_im,
    Complex.add_im, zero_sub, zero_add]
  have hnorm_r : ‖r‖ ^ 2 = r.re ^ 2 + r.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hnorm_r]
  field_simp [ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr h1r))]
  ring

private lemma terminal_storage_pr_iff (s r : ℂ) (τ : ℝ)
    (hs : 0 < s.re) (hτ : 0 < τ) (hr : r ≠ -1) :
    (1 - ‖r‖ ^ 2) / (2 * s.re) ≥ ‖1 + r‖ ^ 2 / (2 * τ * ‖s‖ ^ 2) ↔
      ((1 - r) / (1 + r) - 1 / ((τ : ℂ) * s)).re ≥ 0 := by
  have hs_ne : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs
  have h1r_ne : (1 : ℂ) + r ≠ 0 := by
    intro h; apply hr; linear_combination h
  have h1r_pos : 0 < ‖1 + r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1r_ne)
  have hs_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs_ne)
  have hinv_re : (1 / ((τ : ℂ) * s)).re = s.re / (τ * ‖s‖ ^ 2) := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq]
    simp only [Complex.one_re, Complex.one_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
    field_simp [ne_of_gt hτ, ne_of_gt hs_pos]
    ring
  rw [Complex.sub_re, cayley_re r hr, hinv_re, ge_iff_le, ge_iff_le, sub_nonneg]
  rw [div_le_div_iff₀ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> nlinarith

private lemma real_axis_reflection_bound (σ τ : ℝ) (r : ℂ)
    (hσ : 0 < σ) (hτ : 0 < τ)
    (h : (1 - ‖r‖ ^ 2) / (2 * σ) ≥ ‖1 + r‖ ^ 2 / (2 * τ * σ ^ 2)) :
    ‖1 + r‖ ≤ 2 * τ * σ / (1 + τ * σ) := by
  have h1 : 1 - ‖r‖ ^ 2 ≤ 2 * ‖1 + r‖ - ‖1 + r‖ ^ 2 := by
    have hsq : ‖r‖ ^ 2 = ‖1 + r‖ ^ 2 - 2 * (1 + r).re + 1 := by
      have h1r : ‖1 + r‖ ^ 2 = (1 + r.re) ^ 2 + r.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [sq]
      have hr2 : ‖r‖ ^ 2 = r.re ^ 2 + r.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      simp only [Complex.add_re, Complex.one_re]
      linarith
    have hre_le : (1 + r).re ≤ ‖1 + r‖ := Complex.re_le_norm (1 + r)
    linarith
  have h2 : ‖1 + r‖ ^ 2 / (τ * σ) ≤ 1 - ‖r‖ ^ 2 := by
    rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)] at h
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h3 : ‖1 + r‖ ^ 2 * (1 + τ * σ) ≤ 2 * τ * σ * ‖1 + r‖ := by
    have h2' : ‖1 + r‖ ^ 2 ≤ (1 - ‖r‖ ^ 2) * (τ * σ) := (div_le_iff₀ (mul_pos hτ hσ)).mp h2
    have h1' : (1 - ‖r‖ ^ 2) * (τ * σ) ≤ (2 * ‖1 + r‖ - ‖1 + r‖ ^ 2) * (τ * σ) :=
      mul_le_mul_of_nonneg_right h1 (mul_pos hτ hσ).le
    nlinarith
  by_cases hzero : ‖1 + r‖ = 0
  · rw [hzero]; positivity
  · have hpos : 0 < ‖1 + r‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    rw [le_div_iff₀ (by positivity)]
    nlinarith

private lemma same_spacer_coth_iff (s r : ℂ) (d : ℝ)
    (hs : 0 < s.re) (hd : 0 < d) (hr : r ≠ -1) :
    1 - Complex.exp (-(2 * s * (d : ℂ))) ≠ 0 ∧
    ((1 + Complex.exp (-(2 * s * (d : ℂ)))) /
      (1 - Complex.exp (-(2 * s * (d : ℂ))))).re =
      (1 - Real.exp (-(4 * s.re * d))) /
        ‖1 - Complex.exp (-(2 * s * (d : ℂ)))‖ ^ 2 ∧
    ((1 - ‖r‖ ^ 2) / (2 * s.re) ≥
        ‖1 + r‖ ^ 2 / ‖1 - Complex.exp (-(2 * s * (d : ℂ)))‖ ^ 2 *
          ((1 - Real.exp (-(4 * s.re * d))) / (2 * s.re)) ↔
      ((1 - r) / (1 + r) -
        (1 + Complex.exp (-(2 * s * (d : ℂ)))) /
          (1 - Complex.exp (-(2 * s * (d : ℂ))))).re ≥ 0) := by
  set z : ℂ := Complex.exp (-(2 * s * (d : ℂ)))
  have hz_norm : ‖z‖ = Real.exp (-(2 * s.re * d)) := by
    simp only [z, Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat, zero_mul]
  have hz_lt : ‖z‖ < 1 := by
    rw [hz_norm]
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1z_ne : (1 : ℂ) - z ≠ 0 := by
    intro h
    have hz1 : z = 1 := by linear_combination -h
    rw [hz1, norm_one] at hz_lt
    linarith
  have hz_sq : ‖z‖ ^ 2 = Real.exp (-(4 * s.re * d)) := by
    rw [hz_norm, sq, ← Real.exp_add]
    congr 1; ring
  have hcoth_re : ((1 + z) / (1 - z)).re = (1 - Real.exp (-(4 * s.re * d))) / ‖1 - z‖ ^ 2 := by
    have hneg_ne : -z ≠ -1 := by
      intro h; apply h1z_ne; linear_combination h
    have hc := cayley_re (-z) hneg_ne
    have heq1 : (1 - (-z)) / (1 + (-z)) = (1 + z) / (1 - z) := by ring
    have heq2 : (1 : ℂ) + (-z) = 1 - z := by ring
    rw [heq1, heq2, norm_neg, hz_sq] at hc
    exact hc
  refine ⟨h1z_ne, hcoth_re, ?_⟩
  have h1r_ne : (1 : ℂ) + r ≠ 0 := by
    intro h; apply hr; linear_combination h
  have h1r_pos : 0 < ‖1 + r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1r_ne)
  have h1z_pos : 0 < ‖1 - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1z_ne)
  rw [Complex.sub_re, cayley_re r hr, hcoth_re, ge_iff_le, ge_iff_le, sub_nonneg]
  rw [div_le_div_iff₀ h1z_pos h1r_pos]
  have hmul : ‖1 + r‖ ^ 2 / ‖1 - z‖ ^ 2 * ((1 - Real.exp (-(4 * s.re * d))) / (2 * s.re)) =
      (‖1 + r‖ ^ 2 * (1 - Real.exp (-(4 * s.re * d)))) / (‖1 - z‖ ^ 2 * (2 * s.re)) := by ring
  rw [hmul, div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> nlinarith

public theorem t03_terminal_storage_and_same_spacer_lti_realizability :
    (∀ (d : ℝ) (B : ℝ → ℂ) (μ : ℝ → ℝ),
      0 ≤ d → ContinuousOn B (Set.Icc 0 d) → ContinuousOn μ (Set.Icc 0 d) →
      (∀ z ∈ Set.Icc (0 : ℝ) d, 0 < μ z) →
      ‖∫ z in (0 : ℝ)..d, B z‖ ^ 2 ≤
        (∫ z in (0 : ℝ)..d, μ z) * (∫ z in (0 : ℝ)..d, ‖B z‖ ^ 2 / μ z)) ∧
    (∀ {ι : Type} (s : Finset ι) (w : ι → ℝ) (v : ι → ℂ) (τ : ι → ℝ),
      (∀ i ∈ s, 0 ≤ w i) → (∑ i ∈ s, w i = 1) → (∀ i ∈ s, 0 < τ i) →
      ‖∑ i ∈ s, w i • v i‖ ^ 2 / (2 * ∑ i ∈ s, w i * τ i) ≤
        ∑ i ∈ s, w i * (‖v i‖ ^ 2 / (2 * τ i))) ∧
    (∀ {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (s : Finset ι) (w : ι → ℝ) (y : ι → E),
      (∑ i ∈ s, w i = 1) →
      let ybar := ∑ i ∈ s, w i • y i
      (∑ i ∈ s, w i * ‖y i‖ ^ 2) = ‖ybar‖ ^ 2 + ∑ i ∈ s, w i * ‖y i - ybar‖ ^ 2) ∧
    (∀ (s r : ℂ) (τ : ℝ), 0 < s.re → 0 < τ → r ≠ -1 →
      ((1 - ‖r‖ ^ 2) / (2 * s.re) ≥ ‖1 + r‖ ^ 2 / (2 * τ * ‖s‖ ^ 2) ↔
        ((1 - r) / (1 + r) - 1 / ((τ : ℂ) * s)).re ≥ 0)) ∧
    (∀ (σ τ : ℝ) (r : ℂ), 0 < σ → 0 < τ →
      (1 - ‖r‖ ^ 2) / (2 * σ) ≥ ‖1 + r‖ ^ 2 / (2 * τ * σ ^ 2) →
      ‖1 + r‖ ≤ 2 * τ * σ / (1 + τ * σ)) ∧
    (∀ (s r : ℂ) (d : ℝ), 0 < s.re → 0 < d → r ≠ -1 →
      1 - Complex.exp (-(2 * s * (d : ℂ))) ≠ 0 ∧
      ((1 + Complex.exp (-(2 * s * (d : ℂ)))) /
        (1 - Complex.exp (-(2 * s * (d : ℂ))))).re =
        (1 - Real.exp (-(4 * s.re * d))) /
          ‖1 - Complex.exp (-(2 * s * (d : ℂ)))‖ ^ 2 ∧
      ((1 - ‖r‖ ^ 2) / (2 * s.re) ≥
          ‖1 + r‖ ^ 2 / ‖1 - Complex.exp (-(2 * s * (d : ℂ)))‖ ^ 2 *
            ((1 - Real.exp (-(4 * s.re * d))) / (2 * s.re)) ↔
        ((1 - r) / (1 + r) -
          (1 + Complex.exp (-(2 * s * (d : ℂ)))) /
            (1 - Complex.exp (-(2 * s * (d : ℂ))))).re ≥ 0)) :=
  ⟨physical_cauchy_schwarz,
   fun s w v τ hw hwsum hτ => perspective_convexity s w v τ hw hwsum hτ,
   fun s w y hwsum => arrival_average_variance s w y hwsum,
   terminal_storage_pr_iff,
   real_axis_reflection_bound,
   same_spacer_coth_iff⟩

end CausalLimits
