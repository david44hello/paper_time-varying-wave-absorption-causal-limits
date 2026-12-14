-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CausalLimits.Core.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace CausalLimits

open MeasureTheory Set Filter
open scoped Matrix ComplexOrder MatrixOrder

private lemma cell_energy_gronwall (a b : ℝ) (x v : ℝ → ℂ) (α : ℝ → ℝ)
    (hab : a < b) (hx : ContinuousOn x (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hα : ContinuousOn α (Icc a b)) (hα_pos : ∀ t ∈ Icc a b, 0 < α t) :
    let E := fun t => ∫ u in a..t, (starRingEnd ℂ (x u) * v u).re
    (∀ t ∈ Icc a b, 0 ≤ E t ∧ ‖v t‖ ^ 2 ≤ 4 * α t * E t) →
    E b ≤ (∫ t in a..b, Real.sqrt (α t) * ‖x t‖) ^ 2 := by
  intro E hE
  have hprod_cont : ContinuousOn (fun u => (starRingEnd ℂ (x u) * v u).re) (Icc a b) :=
    Complex.continuous_re.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn hx).mul hv)
  have hrhs_cont : ContinuousOn (fun t => Real.sqrt (α t) * ‖x t‖) (Icc a b) :=
    (hα.sqrt).mul hx.norm
  have hrhs_int : IntervalIntegrable (fun t => Real.sqrt (α t) * ‖x t‖) volume a b :=
    hrhs_cont.intervalIntegrable_of_Icc hab.le
  have hrhs_nn : 0 ≤ ∫ t in a..b, Real.sqrt (α t) * ‖x t‖ :=
    intervalIntegral.integral_nonneg hab.le (fun t _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  -- For every ε > 0, sqrt(E b + ε) - sqrt(ε) ≤ ∫_a^b sqrt(α t) ‖x t‖ dt
  have h_eps : ∀ ε : ℝ, 0 < ε →
      Real.sqrt (E b + ε) - Real.sqrt ε ≤ ∫ t in a..b, Real.sqrt (α t) * ‖x t‖ := by
    intro ε hε
    have hE_deriv : ∀ t ∈ Ioo a b, HasDerivAt E ((starRingEnd ℂ (x t) * v t).re) t := by
      intro t ht
      have hIcc : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2.le
      have hint : IntervalIntegrable (fun u => (starRingEnd ℂ (x u) * v u).re) volume a t :=
        (hprod_cont.mono hIcc).intervalIntegrable_of_Icc ht.1.le
      have hcont_at : ContinuousAt (fun u => (starRingEnd ℂ (x u) * v u).re) t :=
        hprod_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
      have hmeas : StronglyMeasurableAtFilter
          (fun u => (starRingEnd ℂ (x u) * v u).re) (nhds t) volume :=
        ⟨Icc a b, Icc_mem_nhds ht.1 ht.2, hprod_cont.aestronglyMeasurable measurableSet_Icc⟩
      exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
    -- Define G t = (∫ u in a..t, sqrt(α u) ‖x u‖) - sqrt(E t + ε) and show G is monotone on [a, b]
    set G : ℝ → ℝ := fun t => (∫ u in a..t, Real.sqrt (α u) * ‖x u‖) - Real.sqrt (E t + ε)
    have hE_cont : ContinuousOn E (Icc a b) := by
      have hint_all : IntervalIntegrable (fun u => (starRingEnd ℂ (x u) * v u).re) volume a b :=
        hprod_cont.intervalIntegrable_of_Icc hab.le
      intro t ht
      have h1 := intervalIntegral.continuousOn_primitive_interval' hint_all
        (by rw [Set.uIcc_of_le hab.le]; exact ⟨le_rfl, hab.le⟩)
      exact (h1 t (by rw [Set.uIcc_of_le hab.le]; exact ht)).mono (by rw [Set.uIcc_of_le hab.le])
    have hG_cont : ContinuousOn G (Icc a b) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval' hrhs_int
        (by rw [Set.uIcc_of_le hab.le]; exact ⟨le_rfl, hab.le⟩)
      rw [Set.uIcc_of_le hab.le] at h1
      exact h1.sub ((hE_cont.add continuousOn_const).sqrt)
    have hG_deriv : ∀ t ∈ Ioo a b,
        ∃ d : ℝ, HasDerivAt G d t ∧ 0 ≤ d := by
      intro t ht
      have hIcc_t : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2.le
      have h1 : HasDerivAt (fun s => ∫ u in a..s, Real.sqrt (α u) * ‖x u‖)
          (Real.sqrt (α t) * ‖x t‖) t := by
        have hcont_at : ContinuousAt (fun u => Real.sqrt (α u) * ‖x u‖) t :=
          hrhs_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
        exact intervalIntegral.integral_hasDerivAt_right
          ((hrhs_cont.mono hIcc_t).intervalIntegrable_of_Icc ht.1.le)
          ⟨Icc a b, Icc_mem_nhds ht.1 ht.2, hrhs_cont.aestronglyMeasurable measurableSet_Icc⟩
          hcont_at
      have hEt_pos : 0 < E t + ε := by linarith [(hE t (Ioo_subset_Icc_self ht)).1]
      have h2 : HasDerivAt (fun s => Real.sqrt (E s + ε))
          ((starRingEnd ℂ (x t) * v t).re / (2 * Real.sqrt (E t + ε))) t := by
        have hadd : HasDerivAt (fun s => E s + ε) ((starRingEnd ℂ (x t) * v t).re) t :=
          (hE_deriv t ht).add_const ε
        exact hadd.sqrt (ne_of_gt hEt_pos)
      refine ⟨Real.sqrt (α t) * ‖x t‖ -
          (starRingEnd ℂ (x t) * v t).re / (2 * Real.sqrt (E t + ε)), h1.sub h2, ?_⟩
      have ht_mem : t ∈ Icc a b := Ioo_subset_Icc_self ht
      have hre_le : (starRingEnd ℂ (x t) * v t).re ≤ ‖x t‖ * ‖v t‖ := by
        calc (starRingEnd ℂ (x t) * v t).re
            ≤ ‖starRingEnd ℂ (x t) * v t‖ := Complex.re_le_norm _
          _ = ‖x t‖ * ‖v t‖ := by rw [norm_mul, Complex.norm_conj]
      have hv_le : ‖v t‖ ≤ 2 * Real.sqrt (α t) * Real.sqrt (E t + ε) := by
        have hsq_le : ‖v t‖ ^ 2 ≤ (2 * Real.sqrt (α t) * Real.sqrt (E t + ε)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (hα_pos t ht_mem).le, Real.sq_sqrt hEt_pos.le]
          have h4 := (hE t ht_mem).2
          have hαt := (hα_pos t ht_mem).le
          nlinarith
        have hrhs_nn' : 0 ≤ 2 * Real.sqrt (α t) * Real.sqrt (E t + ε) := by positivity
        nlinarith [norm_nonneg (v t)]
      have hnum : (starRingEnd ℂ (x t) * v t).re ≤
          Real.sqrt (α t) * ‖x t‖ * (2 * Real.sqrt (E t + ε)) := by
        have := mul_le_mul_of_nonneg_left hv_le (norm_nonneg (x t))
        linarith
      have hdiv : (starRingEnd ℂ (x t) * v t).re / (2 * Real.sqrt (E t + ε)) ≤
          Real.sqrt (α t) * ‖x t‖ :=
        (div_le_iff₀ (by positivity)).mpr hnum
      linarith
    have hmono : MonotoneOn G (Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hG_cont ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        rcases hG_deriv t ht with ⟨d, hd, _⟩
        exact hd.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rcases hG_deriv t ht with ⟨d, hd, hnn⟩
        rw [hd.deriv]; exact hnn
    have hGa_le_Gb := hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
    have hEa : E a = 0 := intervalIntegral.integral_same
    simp only [G, intervalIntegral.integral_same, hEa, zero_add, zero_sub] at hGa_le_Gb
    linarith
  -- Pass to ε → 0⁺
  have hsqrt_le : Real.sqrt (E b) ≤ ∫ t in a..b, Real.sqrt (α t) * ‖x t‖ := by
    have hlim : Tendsto (fun ε : ℝ => Real.sqrt (E b + ε) - Real.sqrt ε)
        (nhdsWithin 0 (Ioi 0)) (nhds (Real.sqrt (E b))) := by
      have hcont : ContinuousAt (fun ε : ℝ => Real.sqrt (E b + ε) - Real.sqrt ε) 0 :=
        (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add continuousAt_id)).sub
          Real.continuous_sqrt.continuousAt
      simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall (fun ε hε => h_eps ε hε))
  have hEb_nn : 0 ≤ E b := (hE b (right_mem_Icc.mpr hab.le)).1
  calc E b = Real.sqrt (E b) ^ 2 := (Real.sq_sqrt hEb_nn).symm
    _ ≤ (∫ t in a..b, Real.sqrt (α t) * ‖x t‖) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2

private lemma cell_energy_variable_alpha (a b : ℝ) (v : ℝ → ℂ) (α : ℝ → ℝ)
    (hab : a < b) (hv : ContinuousOn v (Icc a b))
    (hα : ContinuousOn α (Icc a b)) (hα_pos : ∀ t ∈ Icc a b, 0 < α t) :
    let x : ℝ → ℂ := fun _ => ((Real.sqrt (b - a))⁻¹ : ℝ)
    let E := fun t => ∫ u in a..t, (starRingEnd ℂ (x u) * v u).re
    (∀ t ∈ Icc a b, 0 ≤ E t ∧ ‖v t‖ ^ 2 ≤ 4 * α t * E t) →
    E b ≤ ∫ t in a..b, α t := by
  intro x E hE
  have hgron := cell_energy_gronwall a b x v α hab continuousOn_const hv hα hα_pos hE
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hx_norm : ∀ t : ℝ, ‖x t‖ = (Real.sqrt (b - a))⁻¹ := by
    intro t
    simp only [x, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hpull : ∫ t in a..b, Real.sqrt (α t) * ‖x t‖ =
      (Real.sqrt (b - a))⁻¹ * ∫ t in a..b, Real.sqrt (α t) := by
    simp_rw [hx_norm, mul_comm _ ((Real.sqrt (b - a))⁻¹)]
    exact intervalIntegral.integral_const_mul _ _
  -- Cauchy-Schwarz: (∫ √α)^2 ≤ (b - a) * ∫ α
  have hcs : (∫ t in a..b, Real.sqrt (α t)) ^ 2 ≤ (b - a) * ∫ t in a..b, α t := by
    have hα_int : IntervalIntegrable α volume a b := hα.intervalIntegrable_of_Icc hab.le
    have hsqα_int : IntervalIntegrable (fun t => Real.sqrt (α t)) volume a b :=
      hα.sqrt.intervalIntegrable_of_Icc hab.le
    have h1_int : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b :=
      intervalIntegrable_const
    set I1 := ∫ t in a..b, Real.sqrt (α t)
    set I2 := ∫ t in a..b, α t
    have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * (b - a) - 2 * s * I1 + I2 := by
      intro s
      have hpt : ∀ t ∈ Icc a b, 0 ≤ s ^ 2 * 1 - 2 * s * Real.sqrt (α t) + α t := by
        intro t ht
        have hsq : Real.sqrt (α t) ^ 2 = α t := Real.sq_sqrt (hα_pos t ht).le
        nlinarith [sq_nonneg (s - Real.sqrt (α t))]
      have heq : ∫ t in a..b, (s ^ 2 * 1 - 2 * s * Real.sqrt (α t) + α t) =
          s ^ 2 * (b - a) - 2 * s * I1 + I2 := by
        rw [intervalIntegral.integral_add
              ((h1_int.const_mul (s ^ 2)).sub (hsqα_int.const_mul (2 * s))) hα_int,
            intervalIntegral.integral_sub (h1_int.const_mul (s ^ 2)) (hsqα_int.const_mul (2 * s)),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const, smul_eq_mul, mul_one]
      rw [← heq]
      exact intervalIntegral.integral_nonneg hab.le hpt
    have hspec := hquad (I1 / (b - a))
    have hcalc : (I1 / (b - a)) ^ 2 * (b - a) - 2 * (I1 / (b - a)) * I1 + I2 =
        ((b - a) * I2 - I1 ^ 2) / (b - a) := by
      field_simp [ne_of_gt hba_pos]; ring
    rw [hcalc, div_nonneg_iff] at hspec
    rcases hspec with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith
  calc E b ≤ (∫ t in a..b, Real.sqrt (α t) * ‖x t‖) ^ 2 := hgron
    _ = (b - a)⁻¹ * (∫ t in a..b, Real.sqrt (α t)) ^ 2 := by
      rw [hpull, mul_pow, inv_pow, Real.sq_sqrt hba_pos.le]
    _ ≤ (b - a)⁻¹ * ((b - a) * ∫ t in a..b, α t) :=
      mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hba_pos.le)
    _ = ∫ t in a..b, α t := by field_simp [ne_of_gt hba_pos]

private lemma diagonal_entry_lower_bound (α h : ℝ) (d : ℂ)
    (_hα : 0 < α) (_hh : 0 < h) (_hαh : α * h < 1) (hd : (1 + d).re ≤ α * h) :
    1 - α * h ≤ ‖d‖ := by
  simp only [Complex.add_re, Complex.one_re] at hd
  have h1 : 1 - α * h ≤ -d.re := by linarith
  have h2 : -d.re ≤ |d.re| := neg_le_abs d.re
  have h3 : |d.re| ≤ ‖d‖ := Complex.abs_re_le_norm d
  linarith

private lemma posDef_det_le_of_sub_psd {N : ℕ} {B G : Matrix (Fin N) (Fin N) ℂ}
    (hB : B.PosDef) (hsub : (G - B).PosSemidef) :
    G.PosDef ∧ 0 < (G.det).re ∧ (B.det).re ≤ (G.det).re := by
  have hG : G.PosDef := by
    have heq : G = B + (G - B) := by abel
    rw [heq]; exact hB.add_posSemidef hsub
  have hG_pos : 0 < (G.det).re := (Complex.lt_def.mp hG.det_pos).1
  set S : Matrix (Fin N) (Fin N) ℂ := CFC.sqrt B
  have hS_sq : S * S = B := by simpa [sq] using CFC.sq_sqrt B
  have hS_psd : S.PosSemidef := by
    have h0 : (0 : Matrix (Fin N) (Fin N) ℂ) ≤ S := CFC.sqrt_nonneg B
    simpa [Matrix.nonneg_iff_posSemidef] using h0
  have hS_herm : Sᴴ = S := hS_psd.isHermitian.eq
  have hS_unit : IsUnit S.det := by
    have hdet : S.det * S.det = B.det := by rw [← Matrix.det_mul, hS_sq]
    have hBu : IsUnit (S.det * S.det) := hdet.symm ▸ (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
    exact isUnit_of_mul_isUnit_left hBu
  have hS_inv_herm : (S⁻¹)ᴴ = S⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hS_herm]
  set C : Matrix (Fin N) (Fin N) ℂ := S⁻¹ * G * S⁻¹
  have hC_ge1 : (C - 1).PosSemidef := by
    have heq : C - 1 = (S⁻¹)ᴴ * (G - B) * S⁻¹ := by
      rw [hS_inv_herm]
      have h1 : S⁻¹ * B * S⁻¹ = 1 := by
        rw [← hS_sq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul S hS_unit,
          Matrix.one_mul, Matrix.mul_nonsing_inv S hS_unit]
      calc S⁻¹ * G * S⁻¹ - 1 = S⁻¹ * G * S⁻¹ - S⁻¹ * B * S⁻¹ := by rw [h1]
        _ = S⁻¹ * (G - B) * S⁻¹ := by noncomm_ring
    rw [heq]; exact hsub.conjTranspose_mul_mul_same S⁻¹
  have hC_herm : C.IsHermitian := by
    have heq : C = (C - 1) + 1 := by abel
    rw [heq]; exact hC_ge1.isHermitian.add Matrix.isHermitian_one
  have hC_eig_ge1 : ∀ i : Fin N, (1 : ℝ) ≤ hC_herm.eigenvalues i := by
    intro i
    set u : Fin N → ℂ := (hC_herm.eigenvectorBasis i).ofLp
    have hu_norm : star u ⬝ᵥ u = 1 := by
      have h1 : ‖hC_herm.eigenvectorBasis i‖ = 1 := hC_herm.eigenvectorBasis.orthonormal.1 i
      have h2 : @inner ℂ _ _ (hC_herm.eigenvectorBasis i) (hC_herm.eigenvectorBasis i) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, h1]; simp
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
      simpa [u, dotProduct, mul_comm] using h2
    have hCu : C *ᵥ u = (hC_herm.eigenvalues i : ℂ) • u := hC_herm.mulVec_eigenvectorBasis i
    have hnn : 0 ≤ (star u ⬝ᵥ ((C - 1) *ᵥ u)).re :=
      (Complex.le_def.mp (hC_ge1.dotProduct_mulVec_nonneg u)).1
    simp only [Matrix.sub_mulVec, hCu, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hu_norm, mul_one, Complex.sub_re, Complex.ofReal_re, Complex.one_re] at hnn
    linarith
  have hC_det_eq : C.det = ∏ i : Fin N, (hC_herm.eigenvalues i : ℂ) := hC_herm.det_eq_prod_eigenvalues
  have hC_det_re : 1 ≤ (C.det).re := by
    rw [hC_det_eq, ← Complex.ofReal_prod, Complex.ofReal_re]
    clear hC_det_eq
    induction (Finset.univ : Finset (Fin N)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (hC_eig_ge1 a) ih
  have hC_det_im : (C.det).im = 0 := by
    rw [hC_det_eq, ← Complex.ofReal_prod, Complex.ofReal_im]
  have hB_det_pos : 0 < (B.det).re := (Complex.lt_def.mp hB.det_pos).1
  have hB_det_im : (B.det).im = 0 := (Complex.lt_def.mp hB.det_pos).2.symm
  have hG_det_eq : G.det = B.det * C.det := by
    have hGC : G = S * C * S := by
      simp only [C]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hS_unit,
        Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul S hS_unit, Matrix.mul_one]
    have h1 : G.det = S.det * C.det * S.det := by rw [hGC, Matrix.det_mul, Matrix.det_mul]
    have h2 : B.det = S.det * S.det := by rw [← hS_sq, Matrix.det_mul]
    rw [h1, h2]; ring
  have hdet_le : (B.det).re ≤ (G.det).re := by
    rw [hG_det_eq, Complex.mul_re, hB_det_im, hC_det_im]
    nlinarith
  exact ⟨hG, hG_pos, hdet_le⟩

private lemma finite_compression_det_and_sv (N : ℕ) (F D : Matrix (Fin N) (Fin N) ℂ) (a : Fin N → ℝ)
    (hD_lt : ∀ i j : Fin N, i < j → D i j = 0)
    (hsub : ((1 : Matrix (Fin N) (Fin N) ℂ) - F * Fᴴ - D * Dᴴ).PosSemidef)
    (hD_diag : ∀ k : Fin N, 0 < 1 - a k ∧ 1 - a k ≤ ‖D k k‖)
    (hH : (F * Fᴴ).IsHermitian) :
    (∏ k : Fin N, (1 - a k) ^ 2) ≤ ‖D.det‖ ^ 2 ∧
    ‖D.det‖ ^ 2 ≤ (((1 : Matrix (Fin N) (Fin N) ℂ) - F * Fᴴ).det).re ∧
    (∀ j : Fin N, 0 ≤ hH.eigenvalues j ∧ hH.eigenvalues j < 1) ∧
    (∑ j : Fin N, -Real.log (1 - hH.eigenvalues j)) ≤
      ∑ k : Fin N, -2 * Real.log (1 - a k) ∧
    (F * Fᴴ).trace.re ≤ ∑ k : Fin N, -2 * Real.log (1 - a k) := by
  have hD_det : D.det = ∏ k : Fin N, D k k := by
    have htri : Dᵀ.BlockTriangular id := by
      intro i j hij
      exact hD_lt j i hij
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
    rfl
  have hD_norm_sq : ‖D.det‖ ^ 2 = ∏ k : Fin N, ‖D k k‖ ^ 2 := by
    rw [hD_det, norm_prod, Finset.prod_pow]
  have hprod_le : (∏ k : Fin N, (1 - a k) ^ 2) ≤ ‖D.det‖ ^ 2 := by
    rw [hD_norm_sq]
    have hstep : ∀ s : Finset (Fin N),
        (∏ k ∈ s, (1 - a k) ^ 2) ≤ ∏ k ∈ s, ‖D k k‖ ^ 2 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons k s hk ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        exact mul_le_mul (pow_le_pow_left₀ (hD_diag k).1.le (hD_diag k).2 2) ih
          (Finset.prod_nonneg (fun j _ => sq_nonneg _)) (sq_nonneg _)
    exact hstep Finset.univ
  have hprod_pos : 0 < ∏ k : Fin N, (1 - a k) ^ 2 :=
    Finset.prod_pos (fun k _ => sq_pos_of_pos (hD_diag k).1)
  have hD_det_ne : D.det ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hprod_le
    linarith
  have hDD_posDef : (D * Dᴴ).PosDef := by
    have hD_unit : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr hD_det_ne)
    have hD_inj : Function.Injective (Dᴴ).mulVec := by
      have hDh_unit : IsUnit Dᴴ := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
        exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hD_det_ne)
      intro u v huv
      have hmul : (Dᴴ)⁻¹ *ᵥ (Dᴴ *ᵥ u) = (Dᴴ)⁻¹ *ᵥ (Dᴴ *ᵥ v) := congrArg _ huv
      have hinv : (Dᴴ)⁻¹ * Dᴴ = 1 :=
        Matrix.nonsing_inv_mul Dᴴ ((Matrix.isUnit_iff_isUnit_det Dᴴ).mp hDh_unit)
      simpa [Matrix.mulVec_mulVec, hinv] using hmul
    have hpd : ((Dᴴ)ᴴ * (1 : Matrix (Fin N) (Fin N) ℂ) * Dᴴ).PosDef :=
      Matrix.PosDef.one.conjTranspose_mul_mul_same hD_inj
    simpa [Matrix.conjTranspose_conjTranspose, Matrix.mul_one] using hpd
  rcases posDef_det_le_of_sub_psd hDD_posDef hsub with ⟨h1FF_pd, _, hdet_le⟩
  have hDD_det_re : ((D * Dᴴ).det).re = ‖D.det‖ ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, mul_comm,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hDD_det_re] at hdet_le
  -- Eigenvalues of F * Fᴴ lie in [0, 1)
  have hFF_psd : (F * Fᴴ).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self Fᴴ
    simpa [Matrix.conjTranspose_conjTranspose] using this
  have heig : ∀ j : Fin N, 0 ≤ hH.eigenvalues j ∧ hH.eigenvalues j < 1 := by
    intro j
    constructor
    · exact hFF_psd.eigenvalues_nonneg j
    · set u : Fin N → ℂ := (hH.eigenvectorBasis j).ofLp
      have hu_norm : star u ⬝ᵥ u = 1 := by
        have h1 : ‖hH.eigenvectorBasis j‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
        have h2 : @inner ℂ _ _ (hH.eigenvectorBasis j) (hH.eigenvectorBasis j) = 1 := by
          rw [inner_self_eq_norm_sq_to_K, h1]; simp
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
        simpa [u, dotProduct, mul_comm] using h2
      have hu_ne : u ≠ 0 := by
        intro h0; rw [h0] at hu_norm; simp at hu_norm
      have hFFu : (F * Fᴴ) *ᵥ u = (hH.eigenvalues j : ℂ) • u := hH.mulVec_eigenvectorBasis j
      have hpos : 0 < (star u ⬝ᵥ (((1 : Matrix (Fin N) (Fin N) ℂ) - F * Fᴴ) *ᵥ u)).re := by
        have := h1FF_pd.dotProduct_mulVec_pos hu_ne
        exact (Complex.lt_def.mp this).1
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, hFFu, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, hu_norm, mul_one, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hpos
      linarith
  -- det(I - F * Fᴴ) = ∏ j, (1 - hH.eigenvalues j)
  have h1FF_det_eq : (((1 : Matrix (Fin N) (Fin N) ℂ) - F * Fᴴ).det).re =
      ∏ j : Fin N, (1 - hH.eigenvalues j) := by
    set U : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
    have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    have hspec : F * Fᴴ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
      have hst := hH.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using hst
    have h1spec : (1 : Matrix (Fin N) (Fin N) ℂ) - F * Fᴴ =
        U * Matrix.diagonal (fun j => ((1 - hH.eigenvalues j : ℝ) : ℂ)) * Uᴴ := by
      have hdiag : (1 : Matrix (Fin N) (Fin N) ℂ) -
          Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
          Matrix.diagonal (fun j => ((1 - hH.eigenvalues j : ℝ) : ℂ)) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [Matrix.diagonal]
        · simp [Matrix.diagonal, hij]
      calc (1 : Matrix (Fin N) (Fin N) ℂ) - F * Fᴴ
          = (1 : Matrix (Fin N) (Fin N) ℂ) -
              U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ :=
            congrArg (fun M => (1 : Matrix (Fin N) (Fin N) ℂ) - M) hspec
        _ = U * (1 : Matrix (Fin N) (Fin N) ℂ) * Uᴴ -
              U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
            rw [Matrix.mul_one, hUU]
        _ = U * ((1 : Matrix (Fin N) (Fin N) ℂ) -
              Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * Uᴴ := by noncomm_ring
        _ = U * Matrix.diagonal (fun j => ((1 - hH.eigenvalues j : ℝ) : ℂ)) * Uᴴ := by rw [hdiag]
    have hdetC : ((1 : Matrix (Fin N) (Fin N) ℂ) - F * Fᴴ).det =
        ∏ j : Fin N, ((1 - hH.eigenvalues j : ℝ) : ℂ) := by
      rw [h1spec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      have hUdet : U.det * (Uᴴ).det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
      calc U.det * (∏ j, ((1 - hH.eigenvalues j : ℝ) : ℂ)) * (Uᴴ).det
          = (U.det * (Uᴴ).det) * (∏ j, ((1 - hH.eigenvalues j : ℝ) : ℂ)) := by ring
        _ = ∏ j, ((1 - hH.eigenvalues j : ℝ) : ℂ) := by rw [hUdet, one_mul]
    rw [hdetC, ← Complex.ofReal_prod, Complex.ofReal_re]
  -- Take -log of both sides
  have hlog_sum : (∑ j : Fin N, -Real.log (1 - hH.eigenvalues j)) ≤
      ∑ k : Fin N, -2 * Real.log (1 - a k) := by
    have hprod_le2 : (∏ k : Fin N, (1 - a k) ^ 2) ≤ ∏ j : Fin N, (1 - hH.eigenvalues j) := by
      rw [← h1FF_det_eq]; exact le_trans hprod_le hdet_le
    have hlog := Real.log_le_log hprod_pos hprod_le2
    rw [Real.log_prod (fun k _ => ne_of_gt (sq_pos_of_pos (hD_diag k).1)),
        Real.log_prod (fun j _ => ne_of_gt (sub_pos.mpr (heig j).2))] at hlog
    have hlhs : ∑ k : Fin N, Real.log ((1 - a k) ^ 2) = ∑ k : Fin N, 2 * Real.log (1 - a k) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Real.log_pow]; norm_num
    rw [hlhs] at hlog
    have hneg : -(∑ j : Fin N, Real.log (1 - hH.eigenvalues j)) ≤
        -(∑ k : Fin N, 2 * Real.log (1 - a k)) := neg_le_neg hlog
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib] at hneg
    convert hneg using 2 with k
    ring
  -- Trace bound: Re tr(F * Fᴴ) = ∑ j, eigenvalues j ≤ ∑ j, -log(1 - eigenvalues j)
  have htrace_eq : (F * Fᴴ).trace.re = ∑ j : Fin N, hH.eigenvalues j := by
    set U : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
    have hU_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    have hspec : F * Fᴴ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
      have hst := hH.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using hst
    have htr : (F * Fᴴ).trace = (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)).trace := by
      calc (F * Fᴴ).trace
          = (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ).trace :=
            congrArg Matrix.trace hspec
        _ = (Uᴴ * U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)).trace := by
            rw [Matrix.trace_mul_cycle]
        _ = (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)).trace := by
            rw [hU_mul, Matrix.one_mul]
    rw [htr, Matrix.trace_diagonal, Complex.re_sum]
    simp
  have htrace_le : (F * Fᴴ).trace.re ≤ ∑ k : Fin N, -2 * Real.log (1 - a k) := by
    rw [htrace_eq]
    refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) hlog_sum
    have h1 := Real.log_le_sub_one_of_pos (sub_pos.mpr (heig j).2)
    linarith
  exact ⟨hprod_le, hdet_le, heig, hlog_sum, htrace_le⟩

private lemma asymptotic_sv_limit (α T : ℝ) (hα : 0 < α) (hT : 0 < T) :
    Tendsto (fun N : ℕ => -2 * (N : ℝ) * Real.log (1 - α * T / (N : ℝ)))
      atTop (nhds (2 * α * T)) ∧
    (∀ (p : ℕ → ℝ),
      (∀ j : ℕ, 0 ≤ p j ∧ p j < 1) →
      (∀ m : ℕ, ∀ᶠ N : ℕ in atTop,
        (∑ j ∈ Finset.range m, -Real.log (1 - p j)) ≤
          -2 * (N : ℝ) * Real.log (1 - α * T / (N : ℝ))) →
      Summable (fun j => -Real.log (1 - p j)) ∧
      (∑' j, -Real.log (1 - p j)) ≤ 2 * α * T ∧
      Summable p ∧
      (∑' j, p j) ≤ 2 * α * T) := by
  have hlim : Tendsto (fun N : ℕ => -2 * (N : ℝ) * Real.log (1 - α * T / (N : ℝ)))
      atTop (nhds (2 * α * T)) := by
    -- Real.log (1 + h) / h → 1 as h → 0
    have hderiv : HasDerivAt (fun h : ℝ => Real.log (1 + h)) 1 0 := by
      have h1 : HasDerivAt (fun h : ℝ => 1 + h) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id (0 : ℝ))
      have h2 := h1.log (by norm_num)
      simpa using h2
    have hslope : Tendsto (fun h : ℝ => Real.log (1 + h) / h) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      have h0 := hasDerivAt_iff_tendsto_slope.mp hderiv
      have heq : slope (fun h : ℝ => Real.log (1 + h)) 0 = fun h : ℝ => Real.log (1 + h) / h := by
        ext h; simp [slope_def_field]
      rwa [heq] at h0
    have hh : Tendsto (fun N : ℕ => -(α * T / (N : ℝ))) atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have h0 : Tendsto (fun N : ℕ => (α * T) / (N : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using h0.neg
      · filter_upwards [eventually_gt_atTop 0] with N hN
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, neg_eq_zero, div_eq_zero_iff,
          Nat.cast_eq_zero]
        push Not
        exact ⟨ne_of_gt (mul_pos hα hT), Nat.ne_of_gt hN⟩
    have hcomp : Tendsto
        (fun N : ℕ => 2 * α * T * (Real.log (1 + -(α * T / (N : ℝ))) / -(α * T / (N : ℝ))))
        atTop (nhds (2 * α * T * 1)) :=
      (hslope.comp hh).const_mul (2 * α * T)
    have hev : (fun N : ℕ => 2 * α * T * (Real.log (1 + -(α * T / (N : ℝ))) / -(α * T / (N : ℝ)))) =ᶠ[atTop]
        fun N : ℕ => -2 * (N : ℝ) * Real.log (1 - α * T / (N : ℝ)) := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
      have hαTne : α * T ≠ 0 := ne_of_gt (mul_pos hα hT)
      rw [← sub_eq_add_neg]
      field_simp [hNne, hαTne]
    rw [tendsto_congr' hev] at hcomp
    simpa using hcomp
  refine ⟨hlim, ?_⟩
  intro p hp hbound
  have hq_nn : ∀ j : ℕ, 0 ≤ -Real.log (1 - p j) := by
    intro j
    have : Real.log (1 - p j) ≤ 0 := Real.log_nonpos (by linarith [(hp j).2]) (by linarith [(hp j).1])
    linarith
  have hpart : ∀ m : ℕ, (∑ j ∈ Finset.range m, -Real.log (1 - p j)) ≤ 2 * α * T := by
    intro m
    exact ge_of_tendsto hlim (hbound m)
  have hq_summ : Summable (fun j => -Real.log (1 - p j)) :=
    summable_of_sum_range_le hq_nn hpart
  have hq_le : (∑' j, -Real.log (1 - p j)) ≤ 2 * α * T :=
    hq_summ.tsum_le_of_sum_range_le hpart
  have hp_le_q : ∀ j : ℕ, p j ≤ -Real.log (1 - p j) := by
    intro j
    have h1 := Real.log_le_sub_one_of_pos (sub_pos.mpr (hp j).2)
    linarith
  have hp_summ : Summable p :=
    Summable.of_nonneg_of_le (fun j => (hp j).1) hp_le_q hq_summ
  have hp_le : (∑' j, p j) ≤ 2 * α * T :=
    le_trans (hp_summ.tsum_le_tsum hp_le_q hq_summ) hq_le
  exact ⟨hq_summ, hq_le, hp_summ, hp_le⟩

public theorem t05_finite_window_singular_value_sum_bound :
    (∀ (a b : ℝ) (x v : ℝ → ℂ) (α : ℝ → ℝ),
      a < b → ContinuousOn x (Set.Icc a b) → ContinuousOn v (Set.Icc a b) →
      ContinuousOn α (Set.Icc a b) → (∀ t ∈ Set.Icc a b, 0 < α t) →
      let E := fun t => ∫ u in a..t, (starRingEnd ℂ (x u) * v u).re
      (∀ t ∈ Set.Icc a b, 0 ≤ E t ∧ ‖v t‖ ^ 2 ≤ 4 * α t * E t) →
      E b ≤ (∫ t in a..b, Real.sqrt (α t) * ‖x t‖) ^ 2) ∧
    (∀ (a b : ℝ) (v : ℝ → ℂ) (α : ℝ → ℝ),
      a < b → ContinuousOn v (Set.Icc a b) → ContinuousOn α (Set.Icc a b) →
      (∀ t ∈ Set.Icc a b, 0 < α t) →
      let x : ℝ → ℂ := fun _ => ((Real.sqrt (b - a))⁻¹ : ℝ)
      let E := fun t => ∫ u in a..t, (starRingEnd ℂ (x u) * v u).re
      (∀ t ∈ Set.Icc a b, 0 ≤ E t ∧ ‖v t‖ ^ 2 ≤ 4 * α t * E t) →
      E b ≤ ∫ t in a..b, α t) ∧
    (∀ (α h : ℝ) (d : ℂ), 0 < α → 0 < h → α * h < 1 →
      (1 + d).re ≤ α * h → 1 - α * h ≤ ‖d‖) ∧
    (∀ (N : ℕ) (F D : Matrix (Fin N) (Fin N) ℂ) (a : Fin N → ℝ),
      (∀ i j : Fin N, i < j → D i j = 0) →
      ((1 : Matrix (Fin N) (Fin N) ℂ) - F * Fᴴ - D * Dᴴ).PosSemidef →
      (∀ k : Fin N, 0 < 1 - a k ∧ 1 - a k ≤ ‖D k k‖) →
      ∀ (hH : (F * Fᴴ).IsHermitian),
        (∏ k : Fin N, (1 - a k) ^ 2) ≤ ‖D.det‖ ^ 2 ∧
        ‖D.det‖ ^ 2 ≤ (((1 : Matrix (Fin N) (Fin N) ℂ) - F * Fᴴ).det).re ∧
        (∀ j : Fin N, 0 ≤ hH.eigenvalues j ∧ hH.eigenvalues j < 1) ∧
        (∑ j : Fin N, -Real.log (1 - hH.eigenvalues j)) ≤
          ∑ k : Fin N, -2 * Real.log (1 - a k) ∧
        (F * Fᴴ).trace.re ≤ ∑ k : Fin N, -2 * Real.log (1 - a k)) ∧
    (∀ (α T : ℝ), 0 < α → 0 < T →
      Filter.Tendsto (fun N : ℕ => -2 * (N : ℝ) * Real.log (1 - α * T / (N : ℝ)))
        Filter.atTop (nhds (2 * α * T)) ∧
      (∀ (p : ℕ → ℝ),
        (∀ j : ℕ, 0 ≤ p j ∧ p j < 1) →
        (∀ m : ℕ, ∀ᶠ N : ℕ in Filter.atTop,
          (∑ j ∈ Finset.range m, -Real.log (1 - p j)) ≤
            -2 * (N : ℝ) * Real.log (1 - α * T / (N : ℝ))) →
        Summable (fun j => -Real.log (1 - p j)) ∧
        (∑' j, -Real.log (1 - p j)) ≤ 2 * α * T ∧
        Summable p ∧
        (∑' j, p j) ≤ 2 * α * T)) :=
  ⟨cell_energy_gronwall, cell_energy_variable_alpha, diagonal_entry_lower_bound,
   finite_compression_det_and_sv, asymptotic_sv_limit⟩

end CausalLimits
