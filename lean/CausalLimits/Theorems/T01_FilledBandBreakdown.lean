-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CausalLimits.Core.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace CausalLimits

open MeasureTheory Set Filter

/-! ### Part 1: Exact Four-Quadrature Product Identity -/

private lemma quad_product_identity (a φ : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    (∏ r ∈ Finset.range 4, |1 + a * Real.cos (φ + (r : ℝ) * (Real.pi / 2))|) =
      1 - a ^ 2 + a ^ 4 / 4 * Real.sin (2 * φ) ^ 2 ∧
    1 - a ^ 2 + a ^ 4 / 4 * Real.sin (2 * φ) ^ 2 ≤ (1 - a ^ 2 / 2) ^ 2 ∧
    (1 - a ^ 2 / 2) ^ 2 < 1 := by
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
  have hprod : (∏ r ∈ Finset.range 4, |1 + a * Real.cos (φ + (r : ℝ) * (Real.pi / 2))|) =
      1 - a ^ 2 + a ^ 4 / 4 * Real.sin (2 * φ) ^ 2 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_zero]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, Nat.cast_ofNat, one_mul,
      hcos1, hcos2, hcos3]
    rw [abs_of_pos h0, show 1 + a * -Real.sin φ = 1 - a * Real.sin φ by ring, abs_of_pos h1,
        show 1 + a * -Real.cos φ = 1 - a * Real.cos φ by ring, abs_of_pos h2, abs_of_pos h3]
    have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
    have hsin2 : Real.sin (2 * φ) = 2 * Real.sin φ * Real.cos φ := Real.sin_two_mul φ
    rw [hsin2]
    linear_combination -a ^ 2 * hsc
  have hsin_le : Real.sin (2 * φ) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_le_one (2 * φ), Real.neg_one_le_sin (2 * φ)]
  have hle : 1 - a ^ 2 + a ^ 4 / 4 * Real.sin (2 * φ) ^ 2 ≤ (1 - a ^ 2 / 2) ^ 2 := by
    nlinarith [pow_nonneg ha0.le 4]
  have hlt : (1 - a ^ 2 / 2) ^ 2 < 1 := by
    have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha0
    have ha2_lt1 : a ^ 2 < 1 := by nlinarith
    nlinarith
  exact ⟨hprod, hle, hlt⟩

/-! ### Part 2: Principal Square Root & Closed-Form Floquet Transfer Bounds -/

private lemma principalSqrt_sq (z : ℂ) : principalSqrt z ^ 2 = z := by
  have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hnn1 : 0 ≤ (‖z‖ + z.re) / 2 := by linarith [neg_le_abs z.re, le_abs_self z.re]
  have hnn2 : 0 ≤ (‖z‖ - z.re) / 2 := by linarith [le_abs_self z.re]
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  apply Complex.ext
  · simp only [sq, Complex.mul_re, principalSqrt]
    have h1 : Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ + z.re) / 2) = (‖z‖ + z.re) / 2 :=
      Real.mul_self_sqrt hnn1
    have h2 : Real.sqrt ((‖z‖ - z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2) = (‖z‖ - z.re) / 2 :=
      Real.mul_self_sqrt hnn2
    split_ifs <;> nlinarith
  · simp only [sq, Complex.mul_im, principalSqrt]
    have hprod : Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2) = |z.im| / 2 := by
      rw [← Real.sqrt_mul hnn1]
      have heq : (‖z‖ + z.re) / 2 * ((‖z‖ - z.re) / 2) = (|z.im| / 2) ^ 2 := by
        rw [div_pow, sq_abs]; nlinarith
      rw [heq, Real.sqrt_sq (by positivity)]
    by_cases him : 0 ≤ z.im
    · simp only [him, ↓reduceIte, one_mul]
      rw [abs_of_nonneg him] at hprod
      linarith
    · simp only [him, ↓reduceIte, neg_mul, one_mul]
      rw [abs_of_neg (lt_of_not_ge him)] at hprod
      linarith

private lemma principalSqrt_re_ge (z : ℂ) (_hz : 0 ≤ z.re) :
    Real.sqrt z.re ≤ (principalSqrt z).re := by
  simp only [principalSqrt]
  exact Real.sqrt_le_sqrt (by linarith [Complex.re_le_norm z])

private lemma principalSqrt_norm_sq (z : ℂ) : ‖principalSqrt z‖ ^ 2 = ‖z‖ := by
  have hsq := principalSqrt_sq z
  have := congrArg norm hsq
  simpa [norm_pow] using this

private lemma exp_neg_I_real (θ : ℝ) :
    Complex.exp (-(Complex.I * (θ : ℂ))) = ⟨Real.cos θ, -Real.sin θ⟩ := by
  have h : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  apply Complex.ext
  · rw [h, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  · rw [h, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

private lemma cavityE_re_im (u : ℝ) :
    (cavityE u).re = (1 - Real.cos (Real.pi * u)) / 2 ∧
    (cavityE u).im = Real.sin (Real.pi * u) / 2 := by
  unfold cavityE
  rw [exp_neg_I_real]
  constructor <;> simp

private lemma cavityO_re_im (u : ℝ) :
    (cavityO u).re = (1 + Real.cos (Real.pi * u)) / 2 ∧
    (cavityO u).im = -Real.sin (Real.pi * u) / 2 := by
  unfold cavityO
  rw [exp_neg_I_real]
  constructor <;> simp

private lemma cavityEO_re_im (u : ℝ) :
    (cavityE u * cavityO u).re = Real.sin (Real.pi * u) ^ 2 / 2 ∧
    (cavityE u * cavityO u).im = Real.sin (Real.pi * u) * Real.cos (Real.pi * u) / 2 := by
  rcases cavityE_re_im u with ⟨hEr, hEi⟩
  rcases cavityO_re_im u with ⟨hOr, hOi⟩
  have hsc : Real.sin (Real.pi * u) ^ 2 + Real.cos (Real.pi * u) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  constructor
  · simp only [Complex.mul_re, hEr, hEi, hOr, hOi]; nlinarith
  · simp only [Complex.mul_im, hEr, hEi, hOr, hOi]; ring

private lemma cavity_basic_norm_bounds (u : ℝ) :
    ‖cavityE u‖ ≤ 1 ∧ ‖cavityO u‖ ≤ 1 ∧ ‖(1 : ℂ) + cavityO u‖ ≤ 2 ∧
    ‖cavityE u * cavityO u‖ ≤ 1 / 2 ∧
    (0 < u → ‖cavityE u‖ ≤ Real.pi * u / 2) := by
  rcases cavityE_re_im u with ⟨hEr, hEi⟩
  rcases cavityO_re_im u with ⟨hOr, hOi⟩
  rcases cavityEO_re_im u with ⟨hEOr, hEOi⟩
  have hsc : Real.sin (Real.pi * u) ^ 2 + Real.cos (Real.pi * u) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have hEnorm2 : ‖cavityE u‖ ^ 2 = (1 - Real.cos (Real.pi * u)) / 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hEr, hEi]; nlinarith
  have hOnorm2 : ‖cavityO u‖ ^ 2 = (1 + Real.cos (Real.pi * u)) / 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hOr, hOi]; nlinarith
  have hE_le1 : ‖cavityE u‖ ≤ 1 := by
    have : ‖cavityE u‖ ^ 2 ≤ 1 := by linarith [Real.neg_one_le_cos (Real.pi * u)]
    nlinarith [norm_nonneg (cavityE u)]
  have hO_le1 : ‖cavityO u‖ ≤ 1 := by
    have : ‖cavityO u‖ ^ 2 ≤ 1 := by linarith [Real.cos_le_one (Real.pi * u)]
    nlinarith [norm_nonneg (cavityO u)]
  have h1O_le2 : ‖(1 : ℂ) + cavityO u‖ ≤ 2 := by
    calc ‖(1 : ℂ) + cavityO u‖ ≤ ‖(1 : ℂ)‖ + ‖cavityO u‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have hEO_le : ‖cavityE u * cavityO u‖ ≤ 1 / 2 := by
    have hsq : ‖cavityE u * cavityO u‖ ^ 2 = Real.sin (Real.pi * u) ^ 2 / 4 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hEOr, hEOi]
      nlinarith
    have hle : ‖cavityE u * cavityO u‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      nlinarith [Real.sin_sq_le_one (Real.pi * u)]
    nlinarith [norm_nonneg (cavityE u * cavityO u)]
  refine ⟨hE_le1, hO_le1, h1O_le2, hEO_le, ?_⟩
  intro hu
  have hhalf : (1 - Real.cos (Real.pi * u)) / 2 = Real.sin (Real.pi * u / 2) ^ 2 := by
    have hcos2 : Real.cos (Real.pi * u) = 1 - 2 * Real.sin (Real.pi * u / 2) ^ 2 := by
      have := Real.cos_two_mul' (Real.pi * u / 2)
      have h2 : 2 * (Real.pi * u / 2) = Real.pi * u := by ring
      rw [h2] at this
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * u / 2)]
    linarith
  have hsin_le : |Real.sin (Real.pi * u / 2)| ≤ Real.pi * u / 2 := by
    have hx_nn : 0 ≤ Real.pi * u / 2 := by positivity
    rw [abs_le]
    refine ⟨?_, Real.sin_le hx_nn⟩
    have hmono : MonotoneOn (fun t : ℝ => t + Real.sin t) (Icc 0 (Real.pi * u / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop)
        (fun t _ => ((hasDerivAt_id' t).fun_add (Real.hasDerivAt_sin t)).differentiableAt.differentiableWithinAt)
        (fun t _ => ?_)
      rw [((hasDerivAt_id' t).fun_add (Real.hasDerivAt_sin t)).deriv]
      linarith [Real.neg_one_le_cos t]
    have h0 := hmono (left_mem_Icc.mpr hx_nn) (right_mem_Icc.mpr hx_nn) hx_nn
    simp only [Real.sin_zero, add_zero] at h0
    linarith
  have hsq : ‖cavityE u‖ ^ 2 ≤ (Real.pi * u / 2) ^ 2 := by
    rw [hEnorm2, hhalf, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
  nlinarith [norm_nonneg (cavityE u), show 0 < Real.pi * u / 2 by positivity]

private lemma floquet_AB_bounds (u : ℝ) :
    Real.sqrt 2 ≤ (floquetA u).re ∧
    Real.sqrt 2 ≤ (floquetB (4 / 5) u).re ∧
    2 ≤ (floquetA u * floquetB (4 / 5) u).re ∧
    2 ≤ ‖floquetA u * floquetB (4 / 5) u‖ ∧
    ‖floquetA u * floquetB (4 / 5) u‖ ≤ 5 / 2 ∧
    4 ≤ ‖floquetB (4 / 5) u * (floquetA u + floquetB (4 / 5) u)‖ ∧
    |(floquetA u * floquetB (4 / 5) u).im| ≤
      (2 / 5 : ℝ) * |Real.sin (Real.pi * u) * Real.cos (Real.pi * u)| ∧
    0 ≤ (Real.sin (Real.pi * u) * Real.cos (Real.pi * u)) *
      (floquetA u * floquetB (4 / 5) u).im := by
  set s := Real.sin (Real.pi * u)
  set c := Real.cos (Real.pi * u)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  rcases cavityEO_re_im u with ⟨hEOr, hEOi⟩
  have hPr : (floquetP u).re = 2 + s ^ 2 / 2 := by simp [floquetP, hEOr, s]
  have hPi : (floquetP u).im = s * c / 2 := by simp [floquetP, hEOi, s, c]
  have hPQr : (floquetP u - floquetQ (4 / 5) u).re = 2 + (9 / 25 : ℝ) * (s ^ 2 / 2) := by
    simp only [floquetP, floquetQ, Complex.sub_re, Complex.add_re, Complex.re_ofNat,
      Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, hEOr]
    ring
  have hPQi : (floquetP u - floquetQ (4 / 5) u).im = (9 / 25 : ℝ) * (s * c / 2) := by
    simp only [floquetP, floquetQ, Complex.sub_im, Complex.add_im, Complex.im_ofNat, zero_add,
      Complex.mul_im, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, hEOi]
    ring
  have hAre : Real.sqrt 2 ≤ (floquetA u).re := by
    have h1 := principalSqrt_re_ge (floquetP u) (by rw [hPr]; positivity)
    exact le_trans (Real.sqrt_le_sqrt (by rw [hPr]; nlinarith [sq_nonneg s])) h1
  have hBre : Real.sqrt 2 ≤ (floquetB (4 / 5) u).re := by
    have h1 := principalSqrt_re_ge (floquetP u - floquetQ (4 / 5) u) (by rw [hPQr]; positivity)
    exact le_trans (Real.sqrt_le_sqrt (by rw [hPQr]; nlinarith [sq_nonneg s])) h1
  have hAnorm : Real.sqrt 2 ≤ ‖floquetA u‖ := le_trans hAre (Complex.re_le_norm _)
  have hBnorm : Real.sqrt 2 ≤ ‖floquetB (4 / 5) u‖ := le_trans hBre (Complex.re_le_norm _)
  have hAB_norm_ge : 2 ≤ ‖floquetA u * floquetB (4 / 5) u‖ := by
    rw [norm_mul]
    calc (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
      _ ≤ ‖floquetA u‖ * ‖floquetB (4 / 5) u‖ :=
        mul_le_mul hAnorm hBnorm (Real.sqrt_nonneg _) (norm_nonneg _)
  have hB_AB_ge : 4 ≤ ‖floquetB (4 / 5) u * (floquetA u + floquetB (4 / 5) u)‖ := by
    rw [norm_mul]
    have hsum : 2 * Real.sqrt 2 ≤ ‖floquetA u + floquetB (4 / 5) u‖ := by
      have := Complex.re_le_norm (floquetA u + floquetB (4 / 5) u)
      simp only [Complex.add_re] at this
      linarith
    calc (4 : ℝ) = Real.sqrt 2 * (2 * Real.sqrt 2) := by
          have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          linarith
      _ ≤ ‖floquetB (4 / 5) u‖ * ‖floquetA u + floquetB (4 / 5) u‖ :=
        mul_le_mul hBnorm hsum (by positivity) (norm_nonneg _)
  -- Norm upper bound ‖A * B‖ ≤ 5/2
  have hAB_norm_le : ‖floquetA u * floquetB (4 / 5) u‖ ≤ 5 / 2 := by
    have hPnorm2 : ‖floquetP u‖ ^ 2 ≤ (51 / 20 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hPr, hPi]
      have hs2 : s ^ 2 ≤ 1 := by nlinarith
      have hsc2 : s ^ 2 * c ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (s ^ 2 - c ^ 2)]
      nlinarith
    have hPQnorm2 : ‖floquetP u - floquetQ (4 / 5) u‖ ^ 2 ≤ (22 / 10 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hPQr, hPQi]
      have hs2 : s ^ 2 ≤ 1 := by nlinarith
      have hsc2 : s ^ 2 * c ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (s ^ 2 - c ^ 2)]
      nlinarith
    have hPnorm : ‖floquetP u‖ ≤ 51 / 20 := by nlinarith [norm_nonneg (floquetP u)]
    have hPQnorm : ‖floquetP u - floquetQ (4 / 5) u‖ ≤ 22 / 10 := by
      nlinarith [norm_nonneg (floquetP u - floquetQ (4 / 5) u)]
    have hsq : ‖floquetA u * floquetB (4 / 5) u‖ ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by
      rw [norm_mul, mul_pow]
      have hAn2 : ‖floquetA u‖ ^ 2 = ‖floquetP u‖ := principalSqrt_norm_sq _
      have hBn2 : ‖floquetB (4 / 5) u‖ ^ 2 = ‖floquetP u - floquetQ (4 / 5) u‖ :=
        principalSqrt_norm_sq _
      rw [hAn2, hBn2]
      nlinarith only [hPnorm, hPQnorm, norm_nonneg (floquetP u),
        norm_nonneg (floquetP u - floquetQ (4 / 5) u)]
    nlinarith only [hsq, norm_nonneg (floquetA u * floquetB (4 / 5) u)]
  -- Exact square (A * B)^2 = P * (P - Q)
  set AB : ℂ := floquetA u * floquetB (4 / 5) u
  have hAB_sq : AB ^ 2 = floquetP u * (floquetP u - floquetQ (4 / 5) u) := by
    have hAsq : floquetA u ^ 2 = floquetP u := principalSqrt_sq _
    have hBsq : floquetB (4 / 5) u ^ 2 = floquetP u - floquetQ (4 / 5) u := principalSqrt_sq _
    simp only [AB, mul_pow, hAsq, hBsq]
  have hAB_sq_re : AB.re ^ 2 - AB.im ^ 2 =
      (floquetP u * (floquetP u - floquetQ (4 / 5) u)).re := by
    have := congrArg Complex.re hAB_sq
    simpa [sq, Complex.mul_re] using this
  have hAB_sq_im : 2 * AB.re * AB.im =
      (floquetP u * (floquetP u - floquetQ (4 / 5) u)).im := by
    have h := congrArg Complex.im hAB_sq
    rw [sq, Complex.mul_im] at h
    linarith
  have hPPQ_re : 4 ≤ (floquetP u * (floquetP u - floquetQ (4 / 5) u)).re := by
    rw [Complex.mul_re, hPr, hPi, hPQr, hPQi]
    have h1 : c ^ 2 ≤ 1 := by nlinarith only [hsc, sq_nonneg s]
    have h2 : s ^ 2 * c ^ 2 ≤ s ^ 2 := by nlinarith only [h1, sq_nonneg s]
    nlinarith only [h2, sq_nonneg s, sq_nonneg (s ^ 2)]
  -- Show AB.re > 0 first, then ≥ 2
  have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    have h1 : Real.sqrt 1 ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    rwa [Real.sqrt_one] at h1
  have hsc_abs_le1 : |s * c| ≤ 1 := by
    have hsq : (s * c) ^ 2 ≤ 1 := by nlinarith only [hsc, sq_nonneg s, sq_nonneg c]
    rw [abs_le]; constructor <;> nlinarith only [hsq]
  have hAim_le : |(floquetA u).im| ≤ 1 := by
    set zA : ℂ := floquetA u
    have hA_sq_im : 2 * zA.re * zA.im = s * c / 2 := by
      have hsqA : zA ^ 2 = floquetP u := principalSqrt_sq _
      have h := congrArg Complex.im hsqA
      rw [sq, Complex.mul_im, hPi] at h
      linarith
    have hre1 : (1 : ℝ) ≤ zA.re := le_trans hsqrt2_ge1 hAre
    have habs : 2 * zA.re * |zA.im| = |s * c| / 2 := by
      have h := congrArg abs hA_sq_im
      rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
          abs_of_pos (show 0 < zA.re by linarith), abs_div,
          abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at h
      exact h
    nlinarith only [habs, hre1, hsc_abs_le1, abs_nonneg zA.im]
  have hBim_le : |(floquetB (4 / 5) u).im| ≤ 1 := by
    set zB : ℂ := floquetB (4 / 5) u
    have hB_sq_im : 2 * zB.re * zB.im = (9 / 25 : ℝ) * (s * c / 2) := by
      have hsqB : zB ^ 2 = floquetP u - floquetQ (4 / 5) u := principalSqrt_sq _
      have h := congrArg Complex.im hsqB
      rw [sq, Complex.mul_im, hPQi] at h
      linarith
    have hre1 : (1 : ℝ) ≤ zB.re := le_trans hsqrt2_ge1 hBre
    have habs : 2 * zB.re * |zB.im| = (9 / 25 : ℝ) * (|s * c| / 2) := by
      have h := congrArg abs hB_sq_im
      rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
          abs_of_pos (show 0 < zB.re by linarith), abs_mul,
          abs_of_pos (show (0 : ℝ) < 9 / 25 by norm_num), abs_div,
          abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at h
      exact h
    nlinarith only [habs, hre1, hsc_abs_le1, abs_nonneg zB.im]
  have hAB_re_pos : 0 < AB.re := by
    simp only [AB, Complex.mul_re]
    have h1 : 2 ≤ (floquetA u).re * (floquetB (4 / 5) u).re := by
      calc (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
        _ ≤ (floquetA u).re * (floquetB (4 / 5) u).re :=
          mul_le_mul hAre hBre (Real.sqrt_nonneg _) (by linarith [Real.sqrt_nonneg 2])
    have h2 : (floquetA u).im * (floquetB (4 / 5) u).im ≤ 1 := by
      have := mul_le_mul hAim_le hBim_le (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at this
      linarith [le_abs_self ((floquetA u).im * (floquetB (4 / 5) u).im)]
    linarith
  have hAB_re_ge2 : 2 ≤ AB.re := by
    have hsq : 4 ≤ AB.re ^ 2 := by nlinarith only [hAB_sq_re, hPPQ_re, sq_nonneg AB.im]
    nlinarith only [hsq, hAB_re_pos]
  have hPPQ_im_eq : (floquetP u * (floquetP u - floquetQ (4 / 5) u)).im =
      s * c * (34 / 25 + (9 / 50 : ℝ) * s ^ 2) := by
    rw [Complex.mul_im, hPr, hPi, hPQr, hPQi]; ring
  have hAB_im_le : |AB.im| ≤ (2 / 5 : ℝ) * |s * c| := by
    have habs : 2 * AB.re * |AB.im| =
        |s * c| * (34 / 25 + (9 / 50 : ℝ) * s ^ 2) := by
      have h := congrArg abs hAB_sq_im
      rw [hPPQ_im_eq, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
          abs_of_pos hAB_re_pos, abs_mul,
          abs_of_pos (show (0 : ℝ) < 34 / 25 + (9 / 50 : ℝ) * s ^ 2 by positivity)] at h
      exact h
    have hs2 : s ^ 2 ≤ 1 := by nlinarith only [hsc, sq_nonneg c]
    nlinarith only [habs, hAB_re_ge2, hs2, abs_nonneg (s * c), abs_nonneg AB.im]
  have hAB_im_sign : 0 ≤ (s * c) * AB.im := by
    have hpos_coeff : 0 < 34 / 25 + (9 / 50 : ℝ) * s ^ 2 := by positivity
    have hmul : 2 * AB.re * ((s * c) * AB.im) =
        (s * c) ^ 2 * (34 / 25 + (9 / 50 : ℝ) * s ^ 2) := by
      linear_combination (s * c) * (hAB_sq_im.trans hPPQ_im_eq)
    have hnn : 0 ≤ (s * c) ^ 2 * (34 / 25 + (9 / 50 : ℝ) * s ^ 2) := by positivity
    nlinarith only [hmul, hnn, hAB_re_pos]
  exact ⟨hAre, hBre, hAB_re_ge2, hAB_norm_ge, hAB_norm_le, hB_AB_ge, hAB_im_le, hAB_im_sign⟩

private lemma floquet_transfer_bounds (u : ℝ) :
    ‖floquetH0 (4 / 5) u‖ ≤ 1 ∧
    ‖floquetH1 (4 / 5) u‖ ≤ 1 ∧
    ‖floquetH2 (4 / 5) u‖ ≤ 1 ∧
    (0 < u → ‖floquetH0 (4 / 5) u + 1‖ ≤ Real.pi * u ∧
      ‖floquetH1 (4 / 5) u‖ ≤ (4 / 5 : ℝ) * Real.pi * u / 4) ∧
    (0 < u → u < 1 → floquetH1 (4 / 5) u ≠ 0) := by
  rcases cavity_basic_norm_bounds u with ⟨hE1, hO1, h1O2, hEO_half, hE_pi⟩
  rcases floquet_AB_bounds u with ⟨hAre, hBre, hABre, hABnorm, _, hBABnorm, hABim_le, hABim_sign⟩
  set s := Real.sin (Real.pi * u)
  set c := Real.cos (Real.pi * u)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  -- ‖H_0‖ ≤ 1
  have hH0_le1 : ‖floquetH0 (4 / 5) u‖ ≤ 1 := by
    set num : ℂ := 2 * cavityE u * (1 + cavityO u)
    set den : ℂ := floquetA u * floquetB (4 / 5) u
    have hden_ne : den ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hH0_eq : floquetH0 (4 / 5) u = (num - den) / den := by
      change num / den - 1 = (num - den) / den
      field_simp [hden_ne]
    rw [hH0_eq, norm_div, div_le_one (by linarith)]
    suffices hsq : ‖num - den‖ ^ 2 ≤ ‖den‖ ^ 2 by
      nlinarith [norm_nonneg (num - den), norm_nonneg den]
    have hexp : ‖den‖ ^ 2 - ‖num - den‖ ^ 2 =
        2 * (num.re * den.re + num.im * den.im) - (num.re ^ 2 + num.im ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      ring
    suffices hmargin : 0 ≤ 2 * (num.re * den.re + num.im * den.im) - (num.re ^ 2 + num.im ^ 2) by
      linarith
    rcases cavityE_re_im u with ⟨hEr, hEi⟩
    rcases cavityO_re_im u with ⟨hOr, hOi⟩
    have hnum_re : num.re = (1 - c) * (2 + c) := by
      simp only [num, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, hEr, hEi, hOr, hOi]
      nlinarith
    have hnum_im : num.im = s * (1 + c) := by
      simp only [num, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, hEr, hEi, hOr, hOi]
      ring
    have hnum_sq : num.re ^ 2 + num.im ^ 2 = (1 - c) * (5 + 3 * c) := by
      rw [hnum_re, hnum_im]
      linear_combination (1 + c) ^ 2 * hsc
    rw [hnum_sq, hnum_re, hnum_im]
    have hc_le1 : c ≤ 1 := Real.cos_le_one _
    have hc_ge : -1 ≤ c := Real.neg_one_le_cos _
    have h1c_nn : 0 ≤ 1 - c := by linarith
    have h2c_nn : 0 ≤ 2 + c := by linarith
    have hre_term : (1 - c) * (3 + c) ≤ 2 * ((1 - c) * (2 + c) * den.re) - (1 - c) * (5 + 3 * c) := by
      have : 2 * ((1 - c) * (2 + c)) * (den.re - 2) ≥ 0 := by nlinarith
      linarith
    by_cases hc0 : 0 ≤ c
    · -- s * den.im ≥ 0 because (s * c) * den.im ≥ 0
      have him_nn : 0 ≤ s * (1 + c) * den.im := by
        by_cases hc_eq : c = 0
        · have him0 : den.im = 0 := by
            have := hABim_le
            rw [hc_eq, mul_zero, abs_zero, mul_zero] at this
            exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
          simp [him0]
        · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_eq)
          have h1 : 0 ≤ s * den.im := by
            have hmul : 0 ≤ c * (s * den.im) := by linarith [hABim_sign]
            exact nonneg_of_mul_nonneg_right hmul hc_pos
          have h2 : 0 ≤ (1 + c) * (s * den.im) := mul_nonneg (by linarith) h1
          linarith
      nlinarith only [hre_term, him_nn, h1c_nn, hc_ge]
    · -- c < 0: |den.im| ≤ (2/5) |s * c| = (2/5) |s| (-c)
      have hc_neg : c < 0 := lt_of_not_ge hc0
      have hsc_abs : |s * c| = |s| * (-c) := by rw [abs_mul, abs_of_neg hc_neg]
      have him_bd : -(4 / 5 : ℝ) * (1 - c) * (1 + c) ^ 2 * (-c) ≤ 2 * (s * (1 + c) * den.im) := by
        have h1c_nn' : 0 ≤ 1 + c := by linarith
        have h1 : |2 * (s * (1 + c) * den.im)| ≤ 2 * |s| * (1 + c) * ((2 / 5 : ℝ) * (|s| * (-c))) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
              abs_of_nonneg h1c_nn']
          rw [hsc_abs] at hABim_le
          have hmul := mul_le_mul_of_nonneg_left hABim_le
            (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (abs_nonneg s)) h1c_nn')
          linarith
        have h2 : 2 * |s| * (1 + c) * ((2 / 5 : ℝ) * (|s| * (-c))) =
            (4 / 5 : ℝ) * (1 - c) * (1 + c) ^ 2 * (-c) := by
          have hs2 : |s| ^ 2 = (1 - c) * (1 + c) := by rw [sq_abs]; linarith
          nlinarith only [hs2]
        rw [h2] at h1
        linarith [neg_le_of_abs_le h1]
      have hpoly : 0 ≤ (3 + c) - (4 / 5 : ℝ) * (1 + c) ^ 2 * (-c) := by
        have h1 : (1 + c) ^ 2 ≤ 1 := by nlinarith only [hc_ge, hc_neg]
        have h2 : (1 + c) ^ 2 * (-c) ≤ 1 := by nlinarith only [h1, hc_ge, hc_neg]
        linarith
      nlinarith only [hre_term, him_bd, hpoly, h1c_nn]
  -- ‖H_1‖ ≤ 1
  have hH1_le1 : ‖floquetH1 (4 / 5) u‖ ≤ 1 := by
    unfold floquetH1
    rw [norm_div, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    rw [div_le_one (by linarith)]
    have : ‖cavityE u‖ * ‖cavityO u‖ = ‖cavityE u * cavityO u‖ := (norm_mul _ _).symm
    linarith
  -- ‖H_2‖ ≤ 1
  have hH2_le1 : ‖floquetH2 (4 / 5) u‖ ≤ 1 := by
    unfold floquetH2
    have hAB_add_ge : 2 * Real.sqrt 2 ≤ ‖floquetA u + floquetB (4 / 5) u‖ := by
      have := Complex.re_le_norm (floquetA u + floquetB (4 / 5) u)
      simp only [Complex.add_re] at this; linarith
    have hAB_add_ne : floquetA u + floquetB (4 / 5) u ≠ 0 :=
      norm_ne_zero_iff.mp (by linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)])
    have hdiff_eq : floquetA u - floquetB (4 / 5) u =
        floquetQ (4 / 5) u / (floquetA u + floquetB (4 / 5) u) := by
      rw [eq_div_iff hAB_add_ne]
      have hsq : (floquetA u - floquetB (4 / 5) u) * (floquetA u + floquetB (4 / 5) u) =
          floquetA u ^ 2 - floquetB (4 / 5) u ^ 2 := by ring
      have hAsq : floquetA u ^ 2 = floquetP u := principalSqrt_sq _
      have hBsq : floquetB (4 / 5) u ^ 2 = floquetP u - floquetQ (4 / 5) u := principalSqrt_sq _
      rw [hsq, hAsq, hBsq]
      ring
    rw [hdiff_eq]
    have hH01_le2 : ‖floquetH0 (4 / 5) u + 1‖ ≤ 2 := by
      have h1 : floquetH0 (4 / 5) u + 1 =
          2 * cavityE u * (1 + cavityO u) / (floquetA u * floquetB (4 / 5) u) := by
        unfold floquetH0; ring
      rw [h1, norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
      rw [div_le_iff₀ (by linarith)]
      have : ‖cavityE u‖ * ‖(1 : ℂ) + cavityO u‖ ≤ 2 := by
        nlinarith [norm_nonneg (cavityE u), norm_nonneg ((1 : ℂ) + cavityO u)]
      linarith
    have hQ_le : ‖floquetQ (4 / 5) u‖ ≤ 1 := by
      unfold floquetQ
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5)]
      linarith
    have hfrac : ‖floquetQ (4 / 5) u / (floquetA u + floquetB (4 / 5) u) /
        (floquetA u + floquetB (4 / 5) u)‖ ≤ 1 / 8 := by
      rw [norm_div, norm_div, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hsq8 : 8 ≤ ‖floquetA u + floquetB (4 / 5) u‖ ^ 2 := by
        have h1 : (2 * Real.sqrt 2) ^ 2 = 8 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [pow_le_pow_left₀ (by positivity) hAB_add_ge 2]
      nlinarith
    have hrew : (floquetH0 (4 / 5) u + 1) *
        (floquetQ (4 / 5) u / (floquetA u + floquetB (4 / 5) u)) /
        (floquetA u + floquetB (4 / 5) u) =
        (floquetH0 (4 / 5) u + 1) *
        (floquetQ (4 / 5) u / (floquetA u + floquetB (4 / 5) u) /
          (floquetA u + floquetB (4 / 5) u)) := by ring
    rw [hrew, norm_mul]
    have hmul := mul_le_mul hH01_le2 hfrac (norm_nonneg _) (by norm_num)
    linarith
  refine ⟨hH0_le1, hH1_le1, hH2_le1, ?_, ?_⟩
  · intro hu
    have hE_u := hE_pi hu
    constructor
    · have h1 : floquetH0 (4 / 5) u + 1 =
          2 * cavityE u * (1 + cavityO u) / (floquetA u * floquetB (4 / 5) u) := by
        unfold floquetH0; ring
      rw [h1, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by linarith)]
      have hprod : ‖cavityE u‖ * ‖(1 : ℂ) + cavityO u‖ ≤ (Real.pi * u / 2) * 2 :=
        mul_le_mul hE_u h1O2 (norm_nonneg _) (by positivity)
      nlinarith only [hprod, hABnorm, show 0 < Real.pi * u by positivity]
    · unfold floquetH1
      rw [norm_div, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5),
          div_le_iff₀ (by linarith)]
      have hprod : ‖cavityE u‖ * ‖cavityO u‖ ≤ (Real.pi * u / 2) * 1 :=
        mul_le_mul hE_u hO1 (norm_nonneg _) (by positivity)
      nlinarith only [hprod, hBABnorm, show 0 < Real.pi * u by positivity]
  · intro hu0 hu1
    unfold floquetH1
    have hden_ne : floquetB (4 / 5) u * (floquetA u + floquetB (4 / 5) u) ≠ 0 :=
      norm_ne_zero_iff.mp (by linarith)
    refine div_ne_zero ?_ hden_ne
    rw [neg_ne_zero]
    have hEO_ne : cavityE u * cavityO u ≠ 0 := by
      rcases cavityEO_re_im u with ⟨hEOr, hEOi⟩
      intro h0
      have hsin0 : Real.sin (Real.pi * u) = 0 := by
        have := congrArg Complex.re h0
        simpa [hEOr] using this
      have hpos : 0 < Real.sin (Real.pi * u) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu0)
          (by nlinarith only [Real.pi_pos, hu1])
      linarith
    have hb_ne : ((4 / 5 : ℝ) : ℂ) ≠ 0 := by norm_num
    rw [mul_assoc (2 * ((4 / 5 : ℝ) : ℂ))]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hb_ne) hEO_ne

private lemma floquetH0_lower_on_half (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    2 / 5 ≤ ‖floquetH0 (4 / 5) u‖ ∧ ‖floquetH1 (4 / 5) u‖ ≤ 1 / 5 := by
  rcases cavity_basic_norm_bounds u with ⟨_, _, _, hEO_half, _⟩
  rcases floquet_AB_bounds u with ⟨_, _, hABre, hABnorm, hABle, hBABnorm, hABim_le, _⟩
  have hH1 : ‖floquetH1 (4 / 5) u‖ ≤ 1 / 5 := by
    unfold floquetH1
    rw [norm_div, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5),
        div_le_iff₀ (by linarith)]
    have : ‖cavityE u‖ * ‖cavityO u‖ = ‖cavityE u * cavityO u‖ := (norm_mul _ _).symm
    linarith
  refine ⟨?_, hH1⟩
  set s := Real.sin (Real.pi * u)
  set c := Real.cos (Real.pi * u)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hs_nn : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hc_nn : 0 ≤ c := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  set num : ℂ := 2 * cavityE u * (1 + cavityO u)
  set den : ℂ := floquetA u * floquetB (4 / 5) u
  have hden_ne : den ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hH0_eq : floquetH0 (4 / 5) u = (num - den) / den := by
    change num / den - 1 = (num - den) / den
    field_simp [hden_ne]
  rw [hH0_eq, norm_div, le_div_iff₀ (by linarith)]
  rcases cavityE_re_im u with ⟨hEr, hEi⟩
  rcases cavityO_re_im u with ⟨hOr, hOi⟩
  have hnum_re : num.re = (1 - c) * (2 + c) := by
    simp only [num, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, hEr, hEi, hOr, hOi]
    nlinarith
  have hnum_im : num.im = s * (1 + c) := by
    simp only [num, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, hEr, hEi, hOr, hOi]
    ring
  have hre_diff : c * (1 + c) ≤ den.re - num.re := by rw [hnum_re]; nlinarith
  have him_diff : s ≤ num.im - den.im := by
    have h1 : den.im ≤ (2 / 5 : ℝ) * (s * c) := by
      have := le_of_abs_le hABim_le
      rwa [abs_of_nonneg (mul_nonneg hs_nn hc_nn)] at this
    rw [hnum_im]
    nlinarith
  have hnorm_ge1 : 1 ≤ ‖num - den‖ := by
    have hsq : 1 ≤ ‖num - den‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      have h1 : (c * (1 + c)) ^ 2 ≤ (num.re - den.re) ^ 2 := by
        have hnn : 0 ≤ c * (1 + c) := mul_nonneg hc_nn (by linarith)
        nlinarith only [hre_diff, hnn]
      have h2 : s ^ 2 ≤ (num.im - den.im) ^ 2 := by nlinarith only [him_diff, hs_nn]
      have h3 : 1 ≤ (c * (1 + c)) ^ 2 + s ^ 2 := by
        have hc3 : 0 ≤ c ^ 3 := pow_nonneg hc_nn 3
        have hc4 : 0 ≤ c ^ 4 := pow_nonneg hc_nn 4
        nlinarith only [hsc, hc3, hc4]
      linarith
    nlinarith only [hsq, norm_nonneg (num - den)]
  linarith

/-! ### Part 3: Filled-Band All-Arrival Integral Bounds & L² Proximity -/

private lemma quad_integral_Ioo_t01 (δ φ : ℝ) (hδ : 0 < δ) :
    -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) / (4 * δ) ≤
      ∫ u in δ..(2 * δ),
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
    simp only [pt]; rw [div_lt_div_iff₀ hd1 hd2]; push_cast; nlinarith
  have hbeta_eq : ∀ k < 4, ∀ u ∈ Ioo (pt k) (pt (k + 1)),
      filledBandBeta δ u = (k : ℝ) * (Real.pi / 2) := by
    intro k hk u hu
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
  have hsub_eval : ∀ k < 4,
      ∫ u in (pt k)..(pt (k + 1)),
        (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)|) / u ^ 2 =
        (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + (k : ℝ) * (Real.pi / 2))|) / (8 * δ) := by
    intro k hk
    have hlt := hpt_mono k hk
    rw [intervalIntegral.integral_of_le hlt.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hcongr : ∫ u in Ioo (pt k) (pt (k + 1)),
          (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)|) / u ^ 2 =
        ∫ u in Ioo (pt k) (pt (k + 1)),
          (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + (k : ℝ) * (Real.pi / 2))|) / u ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioo (fun u hu => by rw [hbeta_eq k hk u hu])
    rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hlt.le]
    set C : ℝ := -Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + (k : ℝ) * (Real.pi / 2))|
    have hftc : ∫ u in (pt k)..(pt (k + 1)), C / u ^ 2 = (-C / pt (k + 1)) - (-C / pt k) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -C / u) ?_ ?_
      · intro u hu
        rw [Set.uIcc_of_le hlt.le] at hu
        have hune : u ≠ 0 := ne_of_gt (lt_of_lt_of_le (hpt_pos k (le_of_lt hk)) hu.1)
        have hd := (hasDerivAt_inv hune).const_mul (-C)
        have hfun : (fun s : ℝ => -C * s⁻¹) = fun s : ℝ => -C / s := by ext s; rw [div_eq_mul_inv]
        rw [hfun] at hd; convert hd using 1; field_simp [hune]
      · exact (continuousOn_const.div (continuousOn_id.pow 2)
          (fun u hu => ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le (hpt_pos k (le_of_lt hk)) hu.1)))).intervalIntegrable_of_Icc hlt.le
    rw [hftc]; simp only [pt]; push_cast; field_simp [ne_of_gt hδ]; ring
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
    exact hconst_int.congr_fun (fun u hu => by rw [hbeta_eq k hk u hu]) measurableSet_Ioo
  have hpt0 : pt 0 = δ := by simp [pt]
  have hpt4 : pt 4 = 2 * δ := by simp [pt]; ring
  have hsplit : ∫ u in δ..(2 * δ),
        (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)|) / u ^ 2 =
      ∑ k ∈ Finset.range 4,
        (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + (k : ℝ) * (Real.pi / 2))|) / (8 * δ) := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := pt) (n := 4)
      (f := fun u => (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)|) / u ^ 2)
      (fun k hk => hint_sub k hk)
    rw [hpt0, hpt4] at hadj
    rw [← hadj]
    exact Finset.sum_congr rfl (fun k hk => hsub_eval k (Finset.mem_range.mp hk))
  rw [hsplit, ← Finset.sum_div, Finset.sum_neg_distrib]
  have hne : ∀ k ∈ Finset.range 4, |1 + (4 / 5 : ℝ) * Real.cos (φ + (k : ℝ) * (Real.pi / 2))| ≠ 0 := by
    intro k _
    exact ne_of_gt (abs_pos.mpr (ne_of_gt (by linarith [Real.neg_one_le_cos (φ + (k : ℝ) * (Real.pi / 2))])))
  rw [← Real.log_prod hne]
  have hprod_pos : 0 < ∏ k ∈ Finset.range 4,
      |1 + (4 / 5 : ℝ) * Real.cos (φ + (k : ℝ) * (Real.pi / 2))| :=
    Finset.prod_pos (fun k hk => abs_pos.mpr (abs_ne_zero.mp (hne k hk)))
  have hprod_le : (∏ k ∈ Finset.range 4,
      |1 + (4 / 5 : ℝ) * Real.cos (φ + (k : ℝ) * (Real.pi / 2))|) ≤ (1 - (4 / 5 : ℝ) ^ 2 / 2) ^ 2 := by
    rcases quad_product_identity (4 / 5) φ (by norm_num) (by norm_num) with ⟨heq, hle, _⟩
    linarith
  have hlog_le := Real.log_le_log hprod_pos hprod_le
  rw [Real.log_pow] at hlog_le; push_cast at hlog_le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma filledBandX_norm_le_one (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100) (u : ℝ) :
    ‖filledBandX δ u‖ ≤ 1 := by
  have hpos_le : ∀ v : ℝ, ‖filledBandXPos δ v‖ ≤ 1 := by
    intro v
    unfold filledBandXPos
    split_ifs with h1 h2 h3 h4
    · rcases floquet_transfer_bounds v with ⟨_, _, _, hpi, _⟩
      rcases hpi (lt_trans hδ0 h1.1) with ⟨hH0_pi, hH1_pi⟩
      have hpi_v : Real.pi * v < 1 / 10 := by
        have := Real.pi_lt_d4
        nlinarith [h1.2]
      have hH0_ge : 1 - Real.pi * v ≤ ‖floquetH0 (4 / 5) v‖ := by
        have htri : ‖(1 : ℂ)‖ ≤ ‖floquetH0 (4 / 5) v + 1‖ + ‖-floquetH0 (4 / 5) v‖ := by
          simpa using norm_add_le (floquetH0 (4 / 5) v + 1) (-floquetH0 (4 / 5) v)
        rw [norm_one, norm_neg] at htri
        linarith
      have h45 : ‖(4 / 5 : ℂ)‖ = (4 / 5 : ℝ) := by norm_num
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, h45, div_le_one (by nlinarith)]
      nlinarith only [hH1_pi, hH0_ge, hpi_v]
    · rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    · rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    · simp
    · simp
  unfold filledBandX
  split_ifs
  · exact hpos_le u
  · rw [Complex.norm_conj]; exact hpos_le (-u)

private lemma filledBandGammaEff_on_low (δ φ u : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (hu : u ∈ Ioo δ (2 * δ)) :
    filledBandGammaEff δ φ u =
      floquetH0 (4 / 5) u * ((1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u) : ℝ) : ℂ) := by
  have hX0 : filledBandX δ u = 2 * floquetH1 (4 / 5) u / ((4 / 5 : ℂ) * floquetH0 (4 / 5) u) := by
    unfold filledBandX filledBandXPos
    have h0 : 0 ≤ u := (lt_trans hδ0 hu.1).le
    simp only [h0, hu.1, hu.2, and_self, ↓reduceIte]
  have hX1 : filledBandX δ (u + 1) = Complex.exp (Complex.I * ↑(filledBandBeta δ u)) := by
    unfold filledBandX filledBandXPos
    have h0 : 0 ≤ u + 1 := by linarith [hu.1]
    have hnot1 : ¬ (δ < u + 1 ∧ u + 1 < 2 * δ) := fun h => by linarith [h.2, hu.1]
    have hnot2 : ¬ (1 - 2 * δ < u + 1 ∧ u + 1 < 1 - δ) := fun h => by linarith [h.2, hu.1]
    have h3 : 1 + δ < u + 1 ∧ u + 1 < 1 + 2 * δ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simp only [h0, ↓reduceIte, hnot1, hnot2, h3, and_self, add_sub_cancel_right]
  have hXm1 : filledBandX δ (u + (-1 : ℤ)) =
      Complex.exp (-(Complex.I * ↑(filledBandBeta δ u))) := by
    unfold filledBandX filledBandXPos
    have hneg : ¬ (0 : ℝ) ≤ u + (-1 : ℤ) := by push_cast; linarith [hu.2]
    have hnot1 : ¬ (δ < -(u + (-1 : ℤ)) ∧ -(u + (-1 : ℤ)) < 2 * δ) := by
      push_cast; intro h; linarith [h.2, hu.2]
    have h2 : 1 - 2 * δ < -(u + (-1 : ℤ)) ∧ -(u + (-1 : ℤ)) < 1 - δ := by
      push_cast; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h1sub : 1 - -(u + ((-1 : ℤ) : ℝ)) = u := by push_cast; ring
    simp only [hneg, ↓reduceIte, hnot1, h2, and_self, h1sub]
    rw [← Complex.exp_conj]
    simp [Complex.conj_I]
  have hXm2 : filledBandX δ (u + (-2 : ℤ)) = 0 := by
    unfold filledBandX filledBandXPos
    have hneg : ¬ (0 : ℝ) ≤ u + (-2 : ℤ) := by push_cast; linarith [hu.2]
    have hv : -(u + ((-2 : ℤ) : ℝ)) = 2 - u := by push_cast; ring
    simp only [hneg, ↓reduceIte, hv]
    have hn1 : ¬ (δ < 2 - u ∧ 2 - u < 2 * δ) := fun h => by linarith [h.2, hu.2]
    have hn2 : ¬ (1 - 2 * δ < 2 - u ∧ 2 - u < 1 - δ) := fun h => by linarith [h.2, hu.2]
    have hn3 : ¬ (1 + δ < 2 - u ∧ 2 - u < 1 + 2 * δ) := fun h => by linarith [h.2, hu.2]
    have hn4 : ¬ (δ ≤ 2 - u ∧ 2 - u ≤ 1 + 2 * δ) := fun h => by linarith [h.2, hu.2, hδ1]
    simp only [hn1, hn2, hn3, hn4, ↓reduceIte, map_zero]
  have hH1_ne : floquetH1 (4 / 5) u ≠ 0 :=
    (floquet_transfer_bounds u).2.2.2.2 (lt_trans hδ0 hu.1) (by linarith [hu.2])
  have hH0_ne : floquetH0 (4 / 5) u ≠ 0 := by
    have hge := (floquetH0_lower_on_half u (lt_trans hδ0 hu.1).le (by linarith [hu.2])).1
    exact norm_ne_zero_iff.mp (by linarith)
  unfold filledBandGammaEff
  have hsum_exp : (∑ j ∈ ({-2, -1, 0, 1} : Finset ℤ),
      floquetH (4 / 5) j u * Complex.exp (Complex.I * ↑((j : ℝ) * φ)) *
        filledBandX δ (u + (j : ℝ))) =
      floquetH0 (4 / 5) u * filledBandX δ u +
      floquetH1 (4 / 5) u * (Complex.exp (Complex.I * ↑(φ + filledBandBeta δ u)) +
        Complex.exp (-(Complex.I * ↑(φ + filledBandBeta δ u)))) := by
    have h4 : ({-2, -1, 0, 1} : Finset ℤ) =
        insert (-2 : ℤ) (insert (-1 : ℤ) (insert (0 : ℤ) {(1 : ℤ)})) := rfl
    rw [h4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
    have hH0 : floquetH (4 / 5) 0 u = floquetH0 (4 / 5) u := by simp [floquetH]
    have hH1p : floquetH (4 / 5) 1 u = floquetH1 (4 / 5) u := by simp [floquetH]
    have hH1m : floquetH (4 / 5) (-1) u = floquetH1 (4 / 5) u := by simp [floquetH]
    have hXm2' : filledBandX δ (u + ((-2 : ℤ) : ℝ)) = 0 := hXm2
    have hXm1' : filledBandX δ (u + ((-1 : ℤ) : ℝ)) =
        Complex.exp (-(Complex.I * ↑(filledBandBeta δ u))) := hXm1
    rw [hXm2', mul_zero, zero_add, hH0, hH1p, hH1m, hXm1']
    simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      add_zero, Int.cast_one, one_mul, hX1]
    have he1 : Complex.exp (Complex.I * ↑φ) * Complex.exp (Complex.I * ↑(filledBandBeta δ u)) =
        Complex.exp (Complex.I * ↑(φ + filledBandBeta δ u)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (Complex.I * ↑(((-1 : ℤ) : ℝ) * φ)) *
        Complex.exp (-(Complex.I * ↑(filledBandBeta δ u))) =
        Complex.exp (-(Complex.I * ↑(φ + filledBandBeta δ u))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [mul_assoc (floquetH1 (4 / 5) u), he2, mul_assoc (floquetH1 (4 / 5) u), he1]
    ring
  rw [hsum_exp]
  have hcos_id : Complex.exp (Complex.I * ↑(φ + filledBandBeta δ u)) +
      Complex.exp (-(Complex.I * ↑(φ + filledBandBeta δ u))) =
      ((2 * Real.cos (φ + filledBandBeta δ u) : ℝ) : ℂ) := by
    have ha : Complex.I * ↑(φ + filledBandBeta δ u) = ↑(φ + filledBandBeta δ u) * Complex.I := by ring
    have hb : -(Complex.I * ↑(φ + filledBandBeta δ u)) = ↑(-(φ + filledBandBeta δ u)) * Complex.I := by
      push_cast; ring
    rw [hb, ha, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hcos_id, hX0]
  push_cast
  field_simp [hH0_ne, hH1_ne]

private lemma filledBandGammaEff_on_mid (δ φ u : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (hu : u ∈ Ioo (2 * δ) (1 / 2 : ℝ)) :
    1 / 5 ≤ ‖filledBandGammaEff δ φ u‖ ∧
    ‖filledBandGammaEff δ φ u‖ ≤ 1 + (4 / 5 : ℝ) * Real.pi * u / 4 := by
  have hX0 : filledBandX δ u = 1 := by
    unfold filledBandX filledBandXPos
    have h0 : 0 ≤ u := by linarith [hu.1]
    have hn1 : ¬ (δ < u ∧ u < 2 * δ) := fun h => by linarith [h.2, hu.1]
    have hn2 : ¬ (1 - 2 * δ < u ∧ u < 1 - δ) := fun h => by linarith [h.1, hu.2]
    have hn3 : ¬ (1 + δ < u ∧ u < 1 + 2 * δ) := fun h => by linarith [h.1, hu.2]
    have h4 : δ ≤ u ∧ u ≤ 1 + 2 * δ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simp [h0, hn1, hn2, hn3, h4]
  have hX1 : filledBandX δ (u + 1) = 0 := by
    unfold filledBandX filledBandXPos
    have h0 : 0 ≤ u + 1 := by linarith [hu.1]
    have hn1 : ¬ (δ < u + 1 ∧ u + 1 < 2 * δ) := fun h => by linarith [h.2, hu.1]
    have hn2 : ¬ (1 - 2 * δ < u + 1 ∧ u + 1 < 1 - δ) := fun h => by linarith [h.2, hu.1]
    have hn3 : ¬ (1 + δ < u + 1 ∧ u + 1 < 1 + 2 * δ) := fun h => by linarith [h.2, hu.1]
    have hn4 : ¬ (δ ≤ u + 1 ∧ u + 1 ≤ 1 + 2 * δ) := fun h => by linarith [h.2, hu.1]
    simp [h0, hn1, hn2, hn3, hn4]
  have hXm2 : filledBandX δ (u + (-2 : ℤ)) = 0 := by
    unfold filledBandX filledBandXPos
    have hneg : ¬ (0 : ℝ) ≤ u + (-2 : ℤ) := by push_cast; linarith [hu.2]
    have hv : -(u + ((-2 : ℤ) : ℝ)) = 2 - u := by push_cast; ring
    simp only [hneg, ↓reduceIte, hv]
    have hn1 : ¬ (δ < 2 - u ∧ 2 - u < 2 * δ) := fun h => by linarith [h.2, hu.2]
    have hn2 : ¬ (1 - 2 * δ < 2 - u ∧ 2 - u < 1 - δ) := fun h => by linarith [h.2, hu.2]
    have hn3 : ¬ (1 + δ < 2 - u ∧ 2 - u < 1 + 2 * δ) := fun h => by linarith [h.2, hu.2]
    have hn4 : ¬ (δ ≤ 2 - u ∧ 2 - u ≤ 1 + 2 * δ) := fun h => by linarith [h.2, hu.2, hδ1]
    simp only [hn1, hn2, hn3, hn4, ↓reduceIte, map_zero]
  have hGeff : filledBandGammaEff δ φ u =
      floquetH0 (4 / 5) u +
      floquetH1 (4 / 5) u * Complex.exp (Complex.I * ↑(((-1 : ℤ) : ℝ) * φ)) *
        filledBandX δ (u + ((-1 : ℤ) : ℝ)) := by
    unfold filledBandGammaEff
    have h4 : ({-2, -1, 0, 1} : Finset ℤ) =
        insert (-2 : ℤ) (insert (-1 : ℤ) (insert (0 : ℤ) {(1 : ℤ)})) := rfl
    rw [h4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, hX0, div_one]
    have hH0 : floquetH (4 / 5) 0 u = floquetH0 (4 / 5) u := by simp [floquetH]
    have hH1m : floquetH (4 / 5) (-1) u = floquetH1 (4 / 5) u := by simp [floquetH]
    have hX1' : filledBandX δ (u + ((1 : ℤ) : ℝ)) = 0 := by simpa using hX1
    rw [hXm2, hX1', hH0, hH1m]
    simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one, add_zero, zero_add, hX0]
    ring
  rw [hGeff]
  have hXm1_le : ‖filledBandX δ (u + ((-1 : ℤ) : ℝ))‖ ≤ 1 := filledBandX_norm_le_one δ hδ0 hδ1 _
  have hexp_norm : ‖Complex.exp (Complex.I * ↑(((-1 : ℤ) : ℝ) * φ))‖ = 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hterm_norm : ‖floquetH1 (4 / 5) u * Complex.exp (Complex.I * ↑(((-1 : ℤ) : ℝ) * φ)) *
      filledBandX δ (u + ((-1 : ℤ) : ℝ))‖ ≤ ‖floquetH1 (4 / 5) u‖ := by
    rw [norm_mul, norm_mul, hexp_norm, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) hXm1_le
  rcases floquetH0_lower_on_half u (by linarith [hu.1]) hu.2.le with ⟨hH0_ge, hH1_le15⟩
  rcases floquet_transfer_bounds u with ⟨hH0_le1, _, _, hpi, _⟩
  rcases hpi (by linarith [hu.1]) with ⟨_, hH1_pi⟩
  constructor
  · have htri := norm_sub_norm_le (floquetH0 (4 / 5) u)
      (-(floquetH1 (4 / 5) u * Complex.exp (Complex.I * ↑(((-1 : ℤ) : ℝ) * φ)) *
        filledBandX δ (u + ((-1 : ℤ) : ℝ))))
    rw [sub_neg_eq_add, norm_neg] at htri
    linarith
  · calc ‖floquetH0 (4 / 5) u +
          floquetH1 (4 / 5) u * Complex.exp (Complex.I * ↑(((-1 : ℤ) : ℝ) * φ)) *
            filledBandX δ (u + ((-1 : ℤ) : ℝ))‖
        ≤ ‖floquetH0 (4 / 5) u‖ +
          ‖floquetH1 (4 / 5) u * Complex.exp (Complex.I * ↑(((-1 : ℤ) : ℝ) * φ)) *
            filledBandX δ (u + ((-1 : ℤ) : ℝ))‖ := norm_add_le _ _
      _ ≤ 1 + (4 / 5 : ℝ) * Real.pi * u / 4 := by linarith

private lemma filledBandGammaEff_on_hi (δ φ u : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (hu : u ∈ Icc (1 / 2 : ℝ) (1 + 2 * δ)) :
    ‖filledBandGammaEff δ φ u‖ ≤ 3 := by
  have hX0_norm : ‖filledBandX δ u‖ = 1 := by
    unfold filledBandX filledBandXPos
    have h0 : 0 ≤ u := by linarith [hu.1]
    have hn1 : ¬ (δ < u ∧ u < 2 * δ) := fun h => by linarith [h.2, hu.1]
    have h4 : δ ≤ u ∧ u ≤ 1 + 2 * δ := ⟨by linarith [hu.1], hu.2⟩
    simp only [h0, ↓reduceIte, hn1, h4, and_self]
    split_ifs
    · rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    · rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    · simp
  have hX1 : filledBandX δ (u + 1) = 0 := by
    unfold filledBandX filledBandXPos
    have h0 : 0 ≤ u + 1 := by linarith [hu.1]
    have hn1 : ¬ (δ < u + 1 ∧ u + 1 < 2 * δ) := fun h => by linarith [h.2, hu.1]
    have hn2 : ¬ (1 - 2 * δ < u + 1 ∧ u + 1 < 1 - δ) := fun h => by linarith [h.2, hu.1]
    have hn3 : ¬ (1 + δ < u + 1 ∧ u + 1 < 1 + 2 * δ) := fun h => by linarith [h.2, hu.1]
    have hn4 : ¬ (δ ≤ u + 1 ∧ u + 1 ≤ 1 + 2 * δ) := fun h => by linarith [h.2, hu.1]
    simp [h0, hn1, hn2, hn3, hn4]
  unfold filledBandGammaEff
  rw [norm_div, hX0_norm, div_one]
  have h4 : ({-2, -1, 0, 1} : Finset ℤ) =
      insert (-2 : ℤ) (insert (-1 : ℤ) (insert (0 : ℤ) {(1 : ℤ)})) := rfl
  rw [h4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  have hX1' : filledBandX δ (u + ((1 : ℤ) : ℝ)) = 0 := by simpa using hX1
  rw [hX1', mul_zero, add_zero]
  have hterm : ∀ j : ℤ,
      ‖floquetH (4 / 5) j u * Complex.exp (Complex.I * ↑((j : ℝ) * φ)) *
        filledBandX δ (u + (j : ℝ))‖ ≤ 1 := by
    intro j
    rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hHj : ‖floquetH (4 / 5) j u‖ ≤ 1 := by
      rcases floquet_transfer_bounds u with ⟨h0, h1, h2, _, _⟩
      unfold floquetH
      split_ifs <;> simp [h0, h1, h2]
    have hXj : ‖filledBandX δ (u + (j : ℝ))‖ ≤ 1 := filledBandX_norm_le_one δ hδ0 hδ1 _
    exact le_trans (mul_le_of_le_one_right (norm_nonneg _) hXj) hHj
  calc ‖_ + (_ + _)‖
      ≤ ‖floquetH (4 / 5) (-2) u * Complex.exp (Complex.I * ↑(((-2 : ℤ) : ℝ) * φ)) *
          filledBandX δ (u + ((-2 : ℤ) : ℝ))‖ +
        ‖floquetH (4 / 5) (-1) u * Complex.exp (Complex.I * ↑(((-1 : ℤ) : ℝ) * φ)) *
          filledBandX δ (u + ((-1 : ℤ) : ℝ))‖ +
        ‖floquetH (4 / 5) 0 u * Complex.exp (Complex.I * ↑(((0 : ℤ) : ℝ) * φ)) *
          filledBandX δ (u + ((0 : ℤ) : ℝ))‖ := by
        linarith [norm_add_le
          (floquetH (4 / 5) (-2) u * Complex.exp (Complex.I * ↑(((-2 : ℤ) : ℝ) * φ)) *
            filledBandX δ (u + ((-2 : ℤ) : ℝ)))
          (floquetH (4 / 5) (-1) u * Complex.exp (Complex.I * ↑(((-1 : ℤ) : ℝ) * φ)) *
            filledBandX δ (u + ((-1 : ℤ) : ℝ)) +
           floquetH (4 / 5) 0 u * Complex.exp (Complex.I * ↑(((0 : ℤ) : ℝ) * φ)) *
            filledBandX δ (u + ((0 : ℤ) : ℝ))),
          norm_add_le
          (floquetH (4 / 5) (-1) u * Complex.exp (Complex.I * ↑(((-1 : ℤ) : ℝ) * φ)) *
            filledBandX δ (u + ((-1 : ℤ) : ℝ)))
          (floquetH (4 / 5) 0 u * Complex.exp (Complex.I * ↑(((0 : ℤ) : ℝ) * φ)) *
            filledBandX δ (u + ((0 : ℤ) : ℝ)))]
    _ ≤ 1 + 1 + 1 := by linarith [hterm (-2), hterm (-1), hterm 0]
    _ = 3 := by norm_num

private lemma measurable_filledBandGammaEff (δ φ : ℝ) :
    Measurable (filledBandGammaEff δ φ) := by
  have hmeas_E : Measurable cavityE := by
    unfold cavityE; fun_prop
  have hmeas_O : Measurable cavityO := by
    unfold cavityO; fun_prop
  have hmeas_psqrt : Measurable principalSqrt := by
    unfold principalSqrt
    have hre : Measurable (fun z : ℂ => Real.sqrt ((‖z‖ + z.re) / 2)) := by fun_prop
    have him : Measurable (fun z : ℂ =>
        (if 0 ≤ z.im then (1 : ℝ) else -1) * Real.sqrt ((‖z‖ - z.re) / 2)) := by
      refine Measurable.mul ?_ (by fun_prop)
      exact Measurable.ite (measurableSet_le measurable_const Complex.continuous_im.measurable)
        measurable_const measurable_const
    exact Complex.equivRealProdCLM.symm.continuous.measurable.comp (hre.prodMk him)
  have hmeas_A : Measurable floquetA := hmeas_psqrt.comp (by unfold floquetP; exact measurable_const.add (hmeas_E.mul hmeas_O))
  have hmeas_B : Measurable (floquetB (4 / 5)) := hmeas_psqrt.comp (by
    unfold floquetP floquetQ
    exact (measurable_const.add (hmeas_E.mul hmeas_O)).sub (measurable_const.mul (hmeas_E.mul hmeas_O)))
  have hmeas_H0 : Measurable (floquetH0 (4 / 5)) := by
    unfold floquetH0
    exact ((measurable_const.mul hmeas_E).mul (measurable_const.add hmeas_O)).div (hmeas_A.mul hmeas_B) |>.sub measurable_const
  have hmeas_H1 : Measurable (floquetH1 (4 / 5)) := by
    unfold floquetH1
    exact (((measurable_const.mul hmeas_E).mul hmeas_O).neg).div (hmeas_B.mul (hmeas_A.add hmeas_B))
  have hmeas_H2 : Measurable (floquetH2 (4 / 5)) := by
    unfold floquetH2
    exact ((hmeas_H0.add measurable_const).mul (hmeas_A.sub hmeas_B)).div (hmeas_A.add hmeas_B)
  have hmeas_H : ∀ j : ℤ, Measurable (floquetH (4 / 5) j) := by
    intro j; unfold floquetH
    split_ifs
    · exact hmeas_H0
    · exact hmeas_H1
    · exact hmeas_H2
    · exact measurable_const
  have hmeas_beta : Measurable (filledBandBeta δ) := by
    unfold filledBandBeta
    exact (measurable_from_top.comp (Int.floor_mono.measurable.comp
      (measurable_const.mul (measurable_const.sub (measurable_const.div measurable_id))))).mul_const _
  have hmeas_XPos : Measurable (filledBandXPos δ) := by
    unfold filledBandXPos
    refine Measurable.ite measurableSet_Ioo ?_ ?_
    · exact (measurable_const.mul hmeas_H1).div (measurable_const.mul hmeas_H0)
    · refine Measurable.ite measurableSet_Ioo ?_ ?_
      · exact Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (hmeas_beta.comp (measurable_const.sub measurable_id))))
      · refine Measurable.ite measurableSet_Ioo ?_ ?_
        · exact Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
              (hmeas_beta.comp (measurable_id.sub measurable_const))))
        · exact Measurable.ite measurableSet_Icc measurable_const measurable_const
  have hmeas_X : Measurable (filledBandX δ) := by
    unfold filledBandX
    exact Measurable.ite (measurableSet_le measurable_const measurable_id) hmeas_XPos
      (Complex.continuous_conj.measurable.comp (hmeas_XPos.comp measurable_neg))
  unfold filledBandGammaEff
  refine Measurable.div ?_ hmeas_X
  refine Finset.measurable_sum _ (fun j _ => ?_)
  exact ((hmeas_H j).mul measurable_const).mul (hmeas_X.comp (measurable_id.add measurable_const))

private lemma filled_band_integrals_and_l2 (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100) :
    (∀ (φ : ℝ),
      -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) / (4 * δ) ≤
        ∫ u in δ..(2 * δ),
          Real.log (1 / ‖filledBandGammaEff δ φ u‖) / u ^ 2 ∧
      -((4 / 5 : ℝ) * Real.pi / 4) * Real.log (1 / (4 * δ)) ≤
        ∫ u in (2 * δ)..(1 / 2 : ℝ),
          Real.log (1 / ‖filledBandGammaEff δ φ u‖) / u ^ 2 ∧
      (∀ u ∈ Set.Icc (1 / 2 : ℝ) (1 + 2 * δ), ‖filledBandGammaEff δ φ u‖ ≤ 3) ∧
      (∀ M : ℝ, 2 ≤ M →
        -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) / (4 * δ) -
            ((4 / 5 : ℝ) * Real.pi / 4) * Real.log (1 / (4 * δ)) - 2 * Real.log 3 ≤
          ∫ u in δ..(1 + 2 * δ),
            min M (Real.log (1 / ‖filledBandGammaEff δ φ u‖)) / u ^ 2) ∧
      (IntervalIntegrable
          (fun u => Real.log (1 / ‖filledBandGammaEff δ φ u‖) / u ^ 2)
          MeasureTheory.volume (1 / 2 : ℝ) (1 + 2 * δ) →
        -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) / (4 * δ) -
            ((4 / 5 : ℝ) * Real.pi / 4) * Real.log (1 / (4 * δ)) - 2 * Real.log 3 ≤
          ∫ u in δ..(1 + 2 * δ),
            Real.log (1 / ‖filledBandGammaEff δ φ u‖) / u ^ 2)) ∧
    ∫ u in δ..(1 + 2 * δ), ‖filledBandX δ u - 1‖ ^ 2 ≤ 20 * δ := by
  have hlog5_lt2 : Real.log 5 < 2 := by
    have h1 : (5 : ℝ) < Real.exp 2 := by
      have hexp1 : (2.71828 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9
        linarith
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have := Real.log_lt_log (by norm_num) h1
    rwa [Real.log_exp] at this
  have hlog6_lt2 : Real.log 6 < 2 := by
    have hexp1 : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h1 : (6 : ℝ) < Real.exp 2 := by nlinarith
    have := Real.log_lt_log (by norm_num) h1
    rwa [Real.log_exp] at this
  constructor
  · intro φ
    set F : ℝ → ℝ := fun u => Real.log (1 / ‖filledBandGammaEff δ φ u‖) / u ^ 2
    have hmeas_F : Measurable F :=
      (Real.measurable_log.comp (measurable_const.div (measurable_filledBandGammaEff δ φ).norm)).div
        (measurable_id.pow_const 2)
    -- (a) Low band [δ, 2δ]
    have hlow_pt : ∀ u ∈ Ioo δ (2 * δ),
        1 / 6 ≤ ‖filledBandGammaEff δ φ u‖ ∧ ‖filledBandGammaEff δ φ u‖ ≤ 2 ∧
        (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)|) / u ^ 2 ≤ F u ∧
        Real.log (1 / ‖filledBandGammaEff δ φ u‖) ≤ 2 := by
      intro u hu
      rw [filledBandGammaEff_on_low δ φ u hδ0 hδ1 hu, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rcases floquet_transfer_bounds u with ⟨hH0_le1, _, _, hpi, _⟩
      rcases hpi (lt_trans hδ0 hu.1) with ⟨hH0_pi, _⟩
      have hH0_ge : 9 / 10 ≤ ‖floquetH0 (4 / 5) u‖ := by
        have htri : ‖(1 : ℂ)‖ ≤ ‖floquetH0 (4 / 5) u + 1‖ + ‖-floquetH0 (4 / 5) u‖ := by
          simpa using norm_add_le (floquetH0 (4 / 5) u + 1) (-floquetH0 (4 / 5) u)
        rw [norm_one, norm_neg] at htri
        have hpi := Real.pi_lt_d4
        have hu_pos : 0 < u := lt_trans hδ0 hu.1
        nlinarith only [htri, hH0_pi, hpi, hu.2, hδ1, hu_pos]
      have hcos_lo : (1 / 5 : ℝ) ≤ |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)| := by
        have hpos : (1 / 5 : ℝ) ≤ 1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u) := by
          linarith [Real.neg_one_le_cos (φ + filledBandBeta δ u)]
        rwa [abs_of_pos (by linarith)]
      have hcos_hi : |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)| ≤ 9 / 5 := by
        have hpos : 0 < 1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u) := by
          linarith [Real.neg_one_le_cos (φ + filledBandBeta δ u)]
        rw [abs_of_pos hpos]; linarith [Real.cos_le_one (φ + filledBandBeta δ u)]
      have hprod_ge : 1 / 6 ≤ ‖floquetH0 (4 / 5) u‖ *
          |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)| := by nlinarith
      have hprod_le : ‖floquetH0 (4 / 5) u‖ *
          |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)| ≤ 2 := by nlinarith
      refine ⟨hprod_ge, hprod_le, ?_, ?_⟩
      · simp only [F, filledBandGammaEff_on_low δ φ u hδ0 hδ1 hu, norm_mul, Complex.norm_real,
          Real.norm_eq_abs]
        rw [one_div, Real.log_inv]
        have h1 : ‖floquetH0 (4 / 5) u‖ * |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)| ≤
            |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)| :=
          mul_le_of_le_one_left (abs_nonneg _) hH0_le1
        have hlog := Real.log_le_log (by linarith) h1
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg u)
      · rw [one_div, Real.log_inv]
        have hlog := Real.log_le_log (by norm_num) hprod_ge
        rw [one_div, Real.log_inv] at hlog
        linarith
    have hF_int_low : IntervalIntegrable F volume δ (2 * δ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
      refine (integrableOn_const (by simp [Real.volume_Ioo] : volume (Ioo δ (2 * δ)) ≠ ⊤)
        (C := 2 / δ ^ 2)).mono' hmeas_F.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rcases hlow_pt u hu with ⟨hge, hle, _, hlog_le2⟩
      simp only [F, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (lt_trans hδ0 hu.1))]
      have hlog_ge : -2 ≤ Real.log (1 / ‖filledBandGammaEff δ φ u‖) := by
        rw [one_div, Real.log_inv]
        have h1 : Real.log ‖filledBandGammaEff δ φ u‖ ≤ Real.log 2 :=
          Real.log_le_log (by linarith) hle
        linarith [Real.log_two_lt_d9]
      have habs : |Real.log (1 / ‖filledBandGammaEff δ φ u‖)| ≤ 2 := abs_le.mpr ⟨hlog_ge, hlog_le2⟩
      have hu2 : δ ^ 2 ≤ u ^ 2 := sq_le_sq' (by linarith [hu.1]) hu.1.le
      calc |Real.log (1 / ‖filledBandGammaEff δ φ u‖)| / u ^ 2
          ≤ 2 / u ^ 2 := div_le_div_of_nonneg_right habs (sq_nonneg u)
        _ ≤ 2 / δ ^ 2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hδ0) hu2
    have hQ_int_low : IntegrableOn
        (fun u => (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)|) / u ^ 2)
        (Ioo δ (2 * δ)) := by
      have hmeas_beta : Measurable (filledBandBeta δ) := by
        unfold filledBandBeta
        exact (measurable_from_top.comp (Int.floor_mono.measurable.comp
          (measurable_const.mul (measurable_const.sub (measurable_const.div measurable_id))))).mul_const _
      have hmeas_Q : Measurable
          (fun u => (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)|) / u ^ 2) :=
        ((Real.measurable_log.comp (continuous_abs.measurable.comp
          (measurable_const.add (measurable_const.mul
          (Real.continuous_cos.measurable.comp (measurable_const.add hmeas_beta)))))).neg).div
          (measurable_id.pow_const 2)
      refine (integrableOn_const (by simp [Real.volume_Ioo] : volume (Ioo δ (2 * δ)) ≠ ⊤)
        (C := Real.log 5 / δ ^ 2)).mono' hmeas_Q.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hpos : (1 / 5 : ℝ) ≤ 1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u) := by
        linarith [Real.neg_one_le_cos (φ + filledBandBeta δ u)]
      have hhi : 1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u) ≤ 9 / 5 := by
        linarith [Real.cos_le_one (φ + filledBandBeta δ u)]
      simp only [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by linarith : 0 < 1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)),
        abs_of_pos (sq_pos_of_pos (lt_trans hδ0 hu.1))]
      have habs : |Real.log (1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u))| ≤ Real.log 5 := by
        rw [abs_le]; constructor
        · calc -Real.log 5 = Real.log (1 / 5) := by rw [one_div, Real.log_inv]
            _ ≤ Real.log (1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)) :=
              Real.log_le_log (by norm_num) hpos
        · exact Real.log_le_log (by linarith) (by linarith)
      have hu2 : δ ^ 2 ≤ u ^ 2 := sq_le_sq' (by linarith [hu.1]) hu.1.le
      calc |Real.log (1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u))| / u ^ 2
          ≤ Real.log 5 / u ^ 2 := div_le_div_of_nonneg_right habs (sq_nonneg u)
        _ ≤ Real.log 5 / δ ^ 2 := div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (sq_pos_of_pos hδ0) hu2
    have hlow_bound : -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) / (4 * δ) ≤ ∫ u in δ..(2 * δ), F u := by
      have h1 := quad_integral_Ioo_t01 δ φ hδ0
      have h2 : ∫ u in δ..(2 * δ),
            (-Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)|) / u ^ 2 ≤
          ∫ u in δ..(2 * δ), F u := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
            ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        exact setIntegral_mono_on hQ_int_low
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp hF_int_low)
          measurableSet_Ioo (fun u hu => (hlow_pt u hu).2.2.1)
      linarith
    -- (b) Mid band [2δ, 1/2]
    have hmid_pt : ∀ u ∈ Ioo (2 * δ) (1 / 2 : ℝ),
        1 / 5 ≤ ‖filledBandGammaEff δ φ u‖ ∧ ‖filledBandGammaEff δ φ u‖ ≤ 2 ∧
        -((4 / 5 : ℝ) * Real.pi / 4) / u ≤ F u ∧
        Real.log (1 / ‖filledBandGammaEff δ φ u‖) ≤ 2 := by
      intro u hu
      rcases filledBandGammaEff_on_mid δ φ u hδ0 hδ1 hu with ⟨hge, hle⟩
      have hle2 : ‖filledBandGammaEff δ φ u‖ ≤ 2 := by
        have hpi := Real.pi_lt_d4
        have hu_pos : 0 < u := by linarith [hu.1]
        nlinarith only [hle, hpi, hu.2, hu_pos]
      refine ⟨hge, hle2, ?_, ?_⟩
      · simp only [F]
        rw [one_div, Real.log_inv]
        have hlog1 : Real.log ‖filledBandGammaEff δ φ u‖ ≤
            Real.log (1 + (4 / 5 : ℝ) * Real.pi * u / 4) :=
          Real.log_le_log (by linarith) hle
        have hlog2 : Real.log (1 + (4 / 5 : ℝ) * Real.pi * u / 4) ≤
            (4 / 5 : ℝ) * Real.pi * u / 4 := by
          have hpos_arg : 0 < 1 + (4 / 5 : ℝ) * Real.pi * u / 4 := by
            have := Real.pi_pos; nlinarith [hu.1]
          have := Real.log_le_sub_one_of_pos hpos_arg
          linarith
        have hdiv : -((4 / 5 : ℝ) * Real.pi * u / 4) / u ^ 2 ≤
            -Real.log ‖filledBandGammaEff δ φ u‖ / u ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg u)
        have hune : u ≠ 0 := ne_of_gt (by linarith [hu.1])
        have heq : -((4 / 5 : ℝ) * Real.pi * u / 4) / u ^ 2 = -((4 / 5 : ℝ) * Real.pi / 4) / u := by
          field_simp [hune]
        linarith
      · rw [one_div, Real.log_inv]
        have hlog := Real.log_le_log (by norm_num) hge
        rw [one_div, Real.log_inv] at hlog
        linarith
    have hF_int_mid : IntervalIntegrable F volume (2 * δ) (1 / 2 : ℝ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
      refine (integrableOn_const (by simp [Real.volume_Ioo] : volume (Ioo (2 * δ) (1 / 2 : ℝ)) ≠ ⊤)
        (C := 2 / (2 * δ) ^ 2)).mono' hmeas_F.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rcases hmid_pt u hu with ⟨_, hle2, _, hlog_le2⟩
      simp only [F, Real.norm_eq_abs, abs_div]
      rw [abs_of_pos (sq_pos_of_pos (by linarith [hu.1] : 0 < u))]
      have hlog_ge : -2 ≤ Real.log (1 / ‖filledBandGammaEff δ φ u‖) := by
        rw [one_div, Real.log_inv]
        have h1 : Real.log ‖filledBandGammaEff δ φ u‖ ≤ Real.log 2 :=
          Real.log_le_log (by linarith [(hmid_pt u hu).1]) hle2
        linarith [Real.log_two_lt_d9]
      have habs : |Real.log (1 / ‖filledBandGammaEff δ φ u‖)| ≤ 2 := abs_le.mpr ⟨hlog_ge, hlog_le2⟩
      have hu2 : (2 * δ) ^ 2 ≤ u ^ 2 := sq_le_sq' (by linarith [hu.1]) hu.1.le
      calc |Real.log (1 / ‖filledBandGammaEff δ φ u‖)| / u ^ 2
          ≤ 2 / u ^ 2 := div_le_div_of_nonneg_right habs (sq_nonneg u)
        _ ≤ 2 / (2 * δ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hu2
    have hmid_bound : -((4 / 5 : ℝ) * Real.pi / 4) * Real.log (1 / (4 * δ)) ≤
        ∫ u in (2 * δ)..(1 / 2 : ℝ), F u := by
      set C : ℝ := (4 / 5 : ℝ) * Real.pi / 4
      have hC_int : IntegrableOn (fun u : ℝ => -C / u) (Ioo (2 * δ) (1 / 2 : ℝ)) :=
        (continuousOn_const.div continuousOn_id
          (fun u hu => ne_of_gt (by dsimp only [id]; linarith [hu.1]))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hmono : ∫ u in (2 * δ)..(1 / 2 : ℝ), (-C / u) ≤ ∫ u in (2 * δ)..(1 / 2 : ℝ), F u := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
            ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        exact setIntegral_mono_on hC_int
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp hF_int_mid)
          measurableSet_Ioo (fun u hu => (hmid_pt u hu).2.2.1)
      have hval : ∫ u in (2 * δ)..(1 / 2 : ℝ), (-C / u) = -C * Real.log (1 / (4 * δ)) := by
        have hftc : ∫ u in (2 * δ)..(1 / 2 : ℝ), (-C / u) =
            (-C * Real.log (1 / 2 : ℝ)) - (-C * Real.log (2 * δ)) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -C * Real.log u) ?_ ?_
          · intro u hu
            rw [Set.uIcc_of_le (by linarith : 2 * δ ≤ 1 / 2)] at hu
            have hune : u ≠ 0 := ne_of_gt (by linarith [hu.1])
            have hd := (Real.hasDerivAt_log hune).const_mul (-C)
            convert hd using 1; ring
          · exact (continuousOn_const.div continuousOn_id
              (fun u hu => ne_of_gt (by dsimp only [id]; linarith [hu.1]))).intervalIntegrable_of_Icc (by linarith)
        rw [hftc]
        have hlog_eq : Real.log (1 / (4 * δ)) = Real.log (1 / 2 : ℝ) - Real.log (2 * δ) := by
          rw [← Real.log_div (by norm_num) (by positivity)]
          congr 1; field_simp [ne_of_gt hδ0]; ring
        have hmul : -C * Real.log (1 / 2 : ℝ) - -C * Real.log (2 * δ) =
            -C * (Real.log (1 / 2 : ℝ) - Real.log (2 * δ)) := by ring
        rw [hmul, ← hlog_eq]
      linarith
    -- (c) High band [1/2, 1 + 2δ]
    have hhi_pt : ∀ u ∈ Icc (1 / 2 : ℝ) (1 + 2 * δ), ‖filledBandGammaEff δ φ u‖ ≤ 3 :=
      fun u hu => filledBandGammaEff_on_hi δ φ u hδ0 hδ1 hu
    have hhi_log_ge : ∀ u ∈ Icc (1 / 2 : ℝ) (1 + 2 * δ),
        -Real.log 3 ≤ Real.log (1 / ‖filledBandGammaEff δ φ u‖) := by
      intro u hu
      by_cases h0 : ‖filledBandGammaEff δ φ u‖ = 0
      · rw [h0, div_zero, Real.log_zero]
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)]
      · have hpos : 0 < ‖filledBandGammaEff δ φ u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        rw [one_div, Real.log_inv]
        linarith [Real.log_le_log hpos (hhi_pt u hu)]
    have hhi_const_val : -2 * Real.log 3 ≤ ∫ u in (1 / 2 : ℝ)..(1 + 2 * δ), (-Real.log 3 / u ^ 2) := by
      set C : ℝ := -Real.log 3
      have hftc : ∫ u in (1 / 2 : ℝ)..(1 + 2 * δ), (C / u ^ 2) =
          (-C / (1 + 2 * δ)) - (-C / (1 / 2 : ℝ)) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -C / u) ?_ ?_
        · intro u hu
          rw [Set.uIcc_of_le (by linarith : (1 / 2 : ℝ) ≤ 1 + 2 * δ)] at hu
          have hune : u ≠ 0 := ne_of_gt (by linarith [hu.1])
          have hd := (hasDerivAt_inv hune).const_mul (-C)
          have hfun : (fun s : ℝ => -C * s⁻¹) = fun s : ℝ => -C / s := by ext s; rw [div_eq_mul_inv]
          rw [hfun] at hd; convert hd using 1; field_simp [hune]
        · exact (continuousOn_const.div (continuousOn_id.pow 2)
            (fun u hu => ne_of_gt (sq_pos_of_pos (by dsimp only [id]; linarith [hu.1])))).intervalIntegrable_of_Icc (by linarith)
      rw [hftc]
      simp only [C, neg_neg]
      have hpos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hdiv_pos : 0 < Real.log 3 / (1 + 2 * δ) := by positivity
      have hhalf : Real.log 3 / (1 / 2 : ℝ) = 2 * Real.log 3 := by ring
      linarith
    refine ⟨hlow_bound, hmid_bound, hhi_pt, ?_, ?_⟩
    · -- Bounded cutoff M ≥ 2
      intro M hM
      set FM : ℝ → ℝ := fun u => min M (Real.log (1 / ‖filledBandGammaEff δ φ u‖)) / u ^ 2
      have hmeas_FM : Measurable FM :=
        (measurable_const.min (Real.measurable_log.comp
          (measurable_const.div (measurable_filledBandGammaEff δ φ).norm))).div
          (measurable_id.pow_const 2)
      have hFM_eq_low : EqOn FM F (Ioo δ (2 * δ)) := by
        intro u hu
        simp only [FM, F, min_eq_right (le_trans (hlow_pt u hu).2.2.2 hM)]
      have hFM_eq_mid : EqOn FM F (Ioo (2 * δ) (1 / 2 : ℝ)) := by
        intro u hu
        simp only [FM, F, min_eq_right (le_trans (hmid_pt u hu).2.2.2 hM)]
      have hFM_int_low : IntervalIntegrable FM volume δ (2 * δ) := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
        exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp hF_int_low).congr_fun
          (fun u hu => (hFM_eq_low hu).symm) measurableSet_Ioo
      have hFM_int_mid : IntervalIntegrable FM volume (2 * δ) (1 / 2 : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
        exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp hF_int_mid).congr_fun
          (fun u hu => (hFM_eq_mid hu).symm) measurableSet_Ioo
      have hFM_int_hi : IntervalIntegrable FM volume (1 / 2 : ℝ) (1 + 2 * δ) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
        refine (integrableOn_const (by simp [Real.volume_Icc] : volume (Icc (1 / 2 : ℝ) (1 + 2 * δ)) ≠ ⊤)
          (C := (M + Real.log 3) / (1 / 2 : ℝ) ^ 2)).mono' hmeas_FM.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        have hlo : -Real.log 3 ≤ min M (Real.log (1 / ‖filledBandGammaEff δ φ u‖)) :=
          le_min (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)]) (hhi_log_ge u hu)
        have hhi' : min M (Real.log (1 / ‖filledBandGammaEff δ φ u‖)) ≤ M := min_le_left _ _
        simp only [FM, Real.norm_eq_abs, abs_div]
        rw [abs_of_pos (sq_pos_of_pos (by linarith [hu.1] : 0 < u))]
        have habs : |min M (Real.log (1 / ‖filledBandGammaEff δ φ u‖))| ≤ M + Real.log 3 := by
          rw [abs_le]; constructor <;> linarith [Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)]
        have hu2 : (1 / 2 : ℝ) ^ 2 ≤ u ^ 2 := sq_le_sq' (by linarith [hu.1]) hu.1
        calc |min M (Real.log (1 / ‖filledBandGammaEff δ φ u‖))| / u ^ 2
            ≤ (M + Real.log 3) / u ^ 2 := div_le_div_of_nonneg_right habs (sq_nonneg u)
          _ ≤ (M + Real.log 3) / (1 / 2 : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)])
              (by norm_num) hu2
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hFM_int_low hFM_int_mid
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hFM_int_low.trans hFM_int_mid) hFM_int_hi
      have hlow_eq : ∫ u in δ..(2 * δ), FM u = ∫ u in δ..(2 * δ), F u := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
            ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        exact setIntegral_congr_fun measurableSet_Ioo hFM_eq_low
      have hmid_eq : ∫ u in (2 * δ)..(1 / 2 : ℝ), FM u = ∫ u in (2 * δ)..(1 / 2 : ℝ), F u := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
            ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        exact setIntegral_congr_fun measurableSet_Ioo hFM_eq_mid
      have hhi_lb : ∫ u in (1 / 2 : ℝ)..(1 + 2 * δ), (-Real.log 3 / u ^ 2) ≤
          ∫ u in (1 / 2 : ℝ)..(1 + 2 * δ), FM u := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((continuousOn_const.div (continuousOn_id.pow 2)
            (fun u hu => ne_of_gt (sq_pos_of_pos (by dsimp only [id]; linarith [hu.1])))).intervalIntegrable_of_Icc (by linarith))
          hFM_int_hi (fun u hu => ?_)
        simp only [FM]
        exact div_le_div_of_nonneg_right
          (le_min (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)]) (hhi_log_ge u hu))
          (sq_nonneg u)
      linarith
    · -- Untruncated integral under IntervalIntegrable on [1/2, 1 + 2δ]
      intro hF_int_hi
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hF_int_low hF_int_mid
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hF_int_low.trans hF_int_mid) hF_int_hi
      have hhi_lb : ∫ u in (1 / 2 : ℝ)..(1 + 2 * δ), (-Real.log 3 / u ^ 2) ≤
          ∫ u in (1 / 2 : ℝ)..(1 + 2 * δ), F u := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((continuousOn_const.div (continuousOn_id.pow 2)
            (fun u hu => ne_of_gt (sq_pos_of_pos (by dsimp only [id]; linarith [hu.1])))).intervalIntegrable_of_Icc (by linarith))
          hF_int_hi (fun u hu => div_le_div_of_nonneg_right (hhi_log_ge u hu) (sq_nonneg u))
      linarith
  · -- L² squared difference ≤ 20 * δ
    set S : Set ℝ := Ioo δ (2 * δ) ∪ Ioo (1 - 2 * δ) (1 - δ) ∪ Ioo (1 + δ) (1 + 2 * δ)
    have hS_meas : MeasurableSet S :=
      (measurableSet_Ioo.union measurableSet_Ioo).union measurableSet_Ioo
    have hpt_le : ∀ u ∈ Icc δ (1 + 2 * δ),
        ‖filledBandX δ u - 1‖ ^ 2 ≤ Set.indicator S (fun _ => (4 : ℝ)) u := by
      intro u hu
      by_cases hmem : u ∈ S
      · rw [Set.indicator_of_mem hmem]
        have h1 : ‖filledBandX δ u - 1‖ ≤ 2 := by
          calc ‖filledBandX δ u - 1‖ ≤ ‖filledBandX δ u‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by rw [norm_one]; linarith [filledBandX_norm_le_one δ hδ0 hδ1 u]
            _ = 2 := by norm_num
        nlinarith [norm_nonneg (filledBandX δ u - 1)]
      · rw [Set.indicator_of_notMem hmem]
        simp only [S, mem_union, mem_Ioo, not_or] at hmem
        rcases hmem with ⟨⟨hn1, hn2⟩, hn3⟩
        have hX1 : filledBandX δ u = 1 := by
          unfold filledBandX filledBandXPos
          have h0 : 0 ≤ u := by linarith [hu.1]
          simp [h0, hn1, hn2, hn3, hu.1, hu.2]
        simp [hX1]
    have hmeas_X : Measurable (fun u => ‖filledBandX δ u - 1‖ ^ 2) := by
      -- reuse measurability via filledBandGammaEff helper? Build directly!
      have hmeas_E : Measurable cavityE := by unfold cavityE; fun_prop
      have hmeas_O : Measurable cavityO := by unfold cavityO; fun_prop
      have hmeas_psqrt : Measurable principalSqrt := by
        unfold principalSqrt
        have hre : Measurable (fun z : ℂ => Real.sqrt ((‖z‖ + z.re) / 2)) := by fun_prop
        have him : Measurable (fun z : ℂ =>
            (if 0 ≤ z.im then (1 : ℝ) else -1) * Real.sqrt ((‖z‖ - z.re) / 2)) :=
          (Measurable.ite (measurableSet_le measurable_const Complex.continuous_im.measurable)
            measurable_const measurable_const).mul (by fun_prop)
        exact Complex.equivRealProdCLM.symm.continuous.measurable.comp (hre.prodMk him)
      have hmeas_A : Measurable floquetA :=
        hmeas_psqrt.comp (by unfold floquetP; exact measurable_const.add (hmeas_E.mul hmeas_O))
      have hmeas_B : Measurable (floquetB (4 / 5)) :=
        hmeas_psqrt.comp (by
          unfold floquetP floquetQ
          exact (measurable_const.add (hmeas_E.mul hmeas_O)).sub
            (measurable_const.mul (hmeas_E.mul hmeas_O)))
      have hmeas_H0 : Measurable (floquetH0 (4 / 5)) := by
        unfold floquetH0
        exact (((measurable_const.mul hmeas_E).mul (measurable_const.add hmeas_O)).div
          (hmeas_A.mul hmeas_B)).sub measurable_const
      have hmeas_H1 : Measurable (floquetH1 (4 / 5)) := by
        unfold floquetH1
        exact (((measurable_const.mul hmeas_E).mul hmeas_O).neg).div
          (hmeas_B.mul (hmeas_A.add hmeas_B))
      have hmeas_beta : Measurable (filledBandBeta δ) := by
        unfold filledBandBeta
        exact (measurable_from_top.comp (Int.floor_mono.measurable.comp
          (measurable_const.mul (measurable_const.sub (measurable_const.div measurable_id))))).mul_const _
      have hmeas_XPos : Measurable (filledBandXPos δ) := by
        unfold filledBandXPos
        refine Measurable.ite measurableSet_Ioo
          ((measurable_const.mul hmeas_H1).div (measurable_const.mul hmeas_H0)) ?_
        refine Measurable.ite measurableSet_Ioo
          (Complex.continuous_exp.measurable.comp (measurable_const.mul
            (Complex.continuous_ofReal.measurable.comp
              (hmeas_beta.comp (measurable_const.sub measurable_id))))) ?_
        refine Measurable.ite measurableSet_Ioo
          (Complex.continuous_exp.measurable.comp (measurable_const.mul
            (Complex.continuous_ofReal.measurable.comp
              (hmeas_beta.comp (measurable_id.sub measurable_const))))) ?_
        exact Measurable.ite measurableSet_Icc measurable_const measurable_const
      have hmeas_X' : Measurable (filledBandX δ) := by
        unfold filledBandX
        exact Measurable.ite (measurableSet_le measurable_const measurable_id) hmeas_XPos
          (Complex.continuous_conj.measurable.comp (hmeas_XPos.comp measurable_neg))
      exact ((hmeas_X'.sub measurable_const).norm).pow_const 2
    have hint_lhs : IntervalIntegrable (fun u => ‖filledBandX δ u - 1‖ ^ 2) volume δ (1 + 2 * δ) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
      refine (integrableOn_const (by simp [Real.volume_Icc] : volume (Icc δ (1 + 2 * δ)) ≠ ⊤)
        (C := 4)).mono' hmeas_X.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖filledBandX δ u - 1‖ ≤ 2 := by
        calc ‖filledBandX δ u - 1‖ ≤ ‖filledBandX δ u‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by rw [norm_one]; linarith [filledBandX_norm_le_one δ hδ0 hδ1 u]
          _ = 2 := by norm_num
      nlinarith [norm_nonneg (filledBandX δ u - 1)]
    have hint_rhs : IntervalIntegrable (Set.indicator S (fun _ => (4 : ℝ))) volume δ (1 + 2 * δ) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
      exact (integrableOn_const (by simp [Real.volume_Icc] : volume (Icc δ (1 + 2 * δ)) ≠ ⊤)).indicator hS_meas
    have hmono := intervalIntegral.integral_mono_on (by linarith) hint_lhs hint_rhs hpt_le
    have hrhs_le : ∫ u in δ..(1 + 2 * δ), Set.indicator S (fun _ => (4 : ℝ)) u ≤ 12 * δ := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have h1 : ∫ u in Ioc δ (1 + 2 * δ), Set.indicator S (fun _ => (4 : ℝ)) u ≤
          ∫ u in S, (4 : ℝ) := by
        rw [setIntegral_indicator hS_meas]
        have hS_fin : volume S < ⊤ := by
          simp only [S]
          refine lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨?_, by simp [Real.volume_Ioo]⟩)
          exact lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨by simp [Real.volume_Ioo], by simp [Real.volume_Ioo]⟩)
        exact setIntegral_mono_set (integrableOn_const hS_fin.ne)
          (ae_restrict_of_forall_mem hS_meas (fun _ _ => by norm_num))
          (Eventually.of_forall Set.inter_subset_right)
      have hvol : volume.real S ≤ 3 * δ := by
        simp only [S, Measure.real_def]
        have hv1 : volume (Ioo δ (2 * δ)) = ENNReal.ofReal δ := by
          rw [Real.volume_Ioo]; congr 1; ring
        have hv2 : volume (Ioo (1 - 2 * δ) (1 - δ)) = ENNReal.ofReal δ := by
          rw [Real.volume_Ioo]; congr 1; ring
        have hv3 : volume (Ioo (1 + δ) (1 + 2 * δ)) = ENNReal.ofReal δ := by
          rw [Real.volume_Ioo]; congr 1; ring
        have hle : volume (Ioo δ (2 * δ) ∪ Ioo (1 - 2 * δ) (1 - δ) ∪ Ioo (1 + δ) (1 + 2 * δ)) ≤
            ENNReal.ofReal (3 * δ) := by
          calc volume (Ioo δ (2 * δ) ∪ Ioo (1 - 2 * δ) (1 - δ) ∪ Ioo (1 + δ) (1 + 2 * δ))
              ≤ volume (Ioo δ (2 * δ) ∪ Ioo (1 - 2 * δ) (1 - δ)) + volume (Ioo (1 + δ) (1 + 2 * δ)) :=
                measure_union_le _ _
            _ ≤ volume (Ioo δ (2 * δ)) + volume (Ioo (1 - 2 * δ) (1 - δ)) +
                volume (Ioo (1 + δ) (1 + 2 * δ)) :=
                add_le_add (measure_union_le _ _) le_rfl
            _ = ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ := by rw [hv1, hv2, hv3]
            _ = ENNReal.ofReal (3 * δ) := by
                rw [← ENNReal.ofReal_add hδ0.le hδ0.le, ← ENNReal.ofReal_add (by linarith) hδ0.le]
                congr 1; ring
        calc (volume (Ioo δ (2 * δ) ∪ Ioo (1 - 2 * δ) (1 - δ) ∪ Ioo (1 + δ) (1 + 2 * δ))).toReal
            ≤ (ENNReal.ofReal (3 * δ)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
          _ = 3 * δ := ENNReal.toReal_ofReal (by linarith)
      have h2 : ∫ _u in S, (4 : ℝ) = volume.real S * 4 := by
        rw [setIntegral_const, smul_eq_mul]
      linarith
    linarith

private lemma filled_band_tendsto :
    Tendsto
      (fun δ : ℝ =>
        -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) / (4 * δ) -
          ((4 / 5 : ℝ) * Real.pi / 4) * Real.log (1 / (4 * δ)) - 2 * Real.log 3)
      (nhdsWithin 0 (Ioi 0)) atTop := by
  set C : ℝ := -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) / 4
  have hC_pos : 0 < C := by
    simp only [C]
    have hlog : Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    linarith
  set K : ℝ := (4 / 5 : ℝ) * Real.pi / 4
  have hK_pos : 0 < K := by simp only [K]; positivity
  have hdom : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0),
      (C / 2) * δ⁻¹ - (K * Real.log (1 / (4 * (C / (2 * K)))) + 2 * Real.log 3) ≤
        -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) / (4 * δ) -
          ((4 / 5 : ℝ) * Real.pi / 4) * Real.log (1 / (4 * δ)) - 2 * Real.log 3 := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ_pos : 0 < δ := hδ
    have hsplit : 1 / (4 * δ) = (1 / (4 * (C / (2 * K)))) * ((C / (2 * K)) * δ⁻¹) := by
      field_simp [ne_of_gt hδ_pos, ne_of_gt hC_pos, ne_of_gt hK_pos]
    have hlog_bd : Real.log (1 / (4 * δ)) ≤
        Real.log (1 / (4 * (C / (2 * K)))) + (C / (2 * K)) * δ⁻¹ := by
      rw [hsplit, Real.log_mul (by positivity) (by positivity)]
      linarith [Real.log_le_sub_one_of_pos (show 0 < (C / (2 * K)) * δ⁻¹ by positivity)]
    have hKmul : K * ((C / (2 * K)) * δ⁻¹) = (C / 2) * δ⁻¹ := by
      field_simp [ne_of_gt hK_pos]
    have hCeq : -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) / (4 * δ) = C * δ⁻¹ := by
      simp only [C]; ring
    rw [hCeq]
    have hmul := mul_le_mul_of_nonneg_left hlog_bd hK_pos.le
    simp only [K] at hmul hKmul ⊢
    linarith
  have hinv_top : Tendsto (fun δ : ℝ => (C / 2) * δ⁻¹ -
      (K * Real.log (1 / (4 * (C / (2 * K)))) + 2 * Real.log 3))
      (nhdsWithin 0 (Ioi 0)) atTop :=
    (Filter.Tendsto.const_mul_atTop (half_pos hC_pos) tendsto_inv_nhdsGT_zero).atTop_add
      tendsto_const_nhds
  exact tendsto_atTop_mono' _ hdom hinv_top

public theorem t01_filled_band_all_arrival_breakdown :
    (∀ (a φ : ℝ), 0 < a → a < 1 →
      (∏ r ∈ Finset.range 4, |1 + a * Real.cos (φ + (r : ℝ) * (Real.pi / 2))|) =
        1 - a ^ 2 + a ^ 4 / 4 * Real.sin (2 * φ) ^ 2 ∧
      1 - a ^ 2 + a ^ 4 / 4 * Real.sin (2 * φ) ^ 2 ≤ (1 - a ^ 2 / 2) ^ 2 ∧
      (1 - a ^ 2 / 2) ^ 2 < 1) ∧
    (∀ (u : ℝ),
      ‖floquetH0 (4 / 5) u‖ ≤ 1 ∧
      ‖floquetH1 (4 / 5) u‖ ≤ 1 ∧
      ‖floquetH2 (4 / 5) u‖ ≤ 1 ∧
      (0 < u → ‖floquetH0 (4 / 5) u + 1‖ ≤ Real.pi * u ∧
        ‖floquetH1 (4 / 5) u‖ ≤ (4 / 5 : ℝ) * Real.pi * u / 4) ∧
      (0 < u → u < 1 → floquetH1 (4 / 5) u ≠ 0)) ∧
    (∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 100 →
      (∀ (φ : ℝ),
        -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) / (4 * δ) ≤
          ∫ u in δ..(2 * δ),
            Real.log (1 / ‖filledBandGammaEff δ φ u‖) / u ^ 2 ∧
        -((4 / 5 : ℝ) * Real.pi / 4) * Real.log (1 / (4 * δ)) ≤
          ∫ u in (2 * δ)..(1 / 2 : ℝ),
            Real.log (1 / ‖filledBandGammaEff δ φ u‖) / u ^ 2 ∧
        (∀ u ∈ Set.Icc (1 / 2 : ℝ) (1 + 2 * δ), ‖filledBandGammaEff δ φ u‖ ≤ 3) ∧
        (∀ M : ℝ, 2 ≤ M →
          -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) / (4 * δ) -
              ((4 / 5 : ℝ) * Real.pi / 4) * Real.log (1 / (4 * δ)) - 2 * Real.log 3 ≤
            ∫ u in δ..(1 + 2 * δ),
              min M (Real.log (1 / ‖filledBandGammaEff δ φ u‖)) / u ^ 2) ∧
        (IntervalIntegrable
            (fun u => Real.log (1 / ‖filledBandGammaEff δ φ u‖) / u ^ 2)
            MeasureTheory.volume (1 / 2 : ℝ) (1 + 2 * δ) →
          -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) / (4 * δ) -
              ((4 / 5 : ℝ) * Real.pi / 4) * Real.log (1 / (4 * δ)) - 2 * Real.log 3 ≤
            ∫ u in δ..(1 + 2 * δ),
              Real.log (1 / ‖filledBandGammaEff δ φ u‖) / u ^ 2)) ∧
      ∫ u in δ..(1 + 2 * δ), ‖filledBandX δ u - 1‖ ^ 2 ≤ 20 * δ) ∧
    Filter.Tendsto
      (fun δ : ℝ =>
        -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) / (4 * δ) -
          ((4 / 5 : ℝ) * Real.pi / 4) * Real.log (1 / (4 * δ)) - 2 * Real.log 3)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
  ⟨quad_product_identity, floquet_transfer_bounds, filled_band_integrals_and_l2, filled_band_tendsto⟩

end CausalLimits
