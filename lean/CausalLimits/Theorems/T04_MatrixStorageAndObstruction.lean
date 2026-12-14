-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CausalLimits.Core.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace CausalLimits

open MeasureTheory Set Filter
open scoped Matrix ComplexOrder MatrixOrder

private lemma posSemidef_re_nonneg {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef)
    (u : Fin m → ℂ) : 0 ≤ (star u ⬝ᵥ (A *ᵥ u)).re := by
  have hle := hA.dotProduct_mulVec_nonneg u
  exact (Complex.le_def.mp hle).1

private lemma posDef_isUnit_det {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.PosDef) :
    IsUnit M.det :=
  (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit

private lemma matrix_storage_completion (m : ℕ) (M R : Matrix (Fin m) (Fin m) ℂ) (σ : ℝ)
    (hσ : 0 < σ) (hM : M.PosDef) :
    let A := (1 : Matrix (Fin m) (Fin m) ℂ) + R
    let Qinv := (1 : Matrix (Fin m) (Fin m) ℂ) + ((σ : ℂ)⁻¹) • M⁻¹
    let Q := Qinv⁻¹
    ((1 : Matrix (Fin m) (Fin m) ℂ) - Rᴴ * R - ((σ : ℂ)⁻¹) • (Aᴴ * M⁻¹ * A)).PosSemidef →
    Qinv.PosDef ∧
    (A + Aᴴ - Aᴴ * Qinv * A).PosSemidef ∧
    (∀ u : Fin m → ℂ,
      (star u ⬝ᵥ (A *ᵥ u)).re ≤ 2 * (star u ⬝ᵥ (Q *ᵥ u)).re ∧
      (star u ⬝ᵥ (Q *ᵥ u)).re ≤ σ * (star u ⬝ᵥ (M *ᵥ u)).re) ∧
    (A.trace).re ≤ 2 * σ * (M.trace).re := by
  intro A Qinv Q hhyp
  have hMinv : M⁻¹.PosDef := hM.inv
  have hσinv_pos : (0 : ℂ) < (σ : ℂ)⁻¹ := by
    rw [Complex.lt_def]
    simp [inv_pos.mpr hσ]
  have hQinv : Qinv.PosDef := by
    have h1 : (1 : Matrix (Fin m) (Fin m) ℂ).PosDef := Matrix.PosDef.one
    have h2 : (((σ : ℂ)⁻¹) • M⁻¹).PosDef := hMinv.smul hσinv_pos
    exact h1.add h2
  have hQ : Q.PosDef := hQinv.inv
  have hQinv_mul_Q : Qinv * Q = 1 := Matrix.mul_nonsing_inv Qinv (posDef_isUnit_det hQinv)
  have hQ_mul_Qinv : Q * Qinv = 1 := Matrix.nonsing_inv_mul Qinv (posDef_isUnit_det hQinv)
  have hM_mul_Minv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (posDef_isUnit_det hM)
  have hMinv_mul_M : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (posDef_isUnit_det hM)
  have hA_eq : A + Aᴴ - Aᴴ * Qinv * A =
      (1 : Matrix (Fin m) (Fin m) ℂ) - Rᴴ * R - ((σ : ℂ)⁻¹) • (Aᴴ * M⁻¹ * A) := by
    simp only [Qinv, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.smul_mul]
    simp only [A, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  have hA_psd : (A + Aᴴ - Aᴴ * Qinv * A).PosSemidef := by
    rwa [hA_eq]
  have hvec : ∀ u : Fin m → ℂ,
      (star u ⬝ᵥ (A *ᵥ u)).re ≤ 2 * (star u ⬝ᵥ (Q *ᵥ u)).re ∧
      (star u ⬝ᵥ (Q *ᵥ u)).re ≤ σ * (star u ⬝ᵥ (M *ᵥ u)).re := by
    intro u
    constructor
    · set w : Fin m → ℂ := A *ᵥ u - (2 : ℂ) • (Q *ᵥ u)
      have hw_nn : 0 ≤ (star w ⬝ᵥ (Qinv *ᵥ w)).re := posSemidef_re_nonneg hQinv.posSemidef w
      have hQinv_Q_u : Qinv *ᵥ (Q *ᵥ u) = u := by
        rw [Matrix.mulVec_mulVec, hQinv_mul_Q, Matrix.one_mulVec]
      have hQ_herm : Qᴴ = Q := hQ.isHermitian.eq
      have hstar_Au_u : (star (A *ᵥ u) ⬝ᵥ u).re = (star u ⬝ᵥ (A *ᵥ u)).re := by
        have h1 : star (star u ⬝ᵥ (A *ᵥ u)) = star (A *ᵥ u) ⬝ᵥ u := by
          simp [dotProduct, mul_comm]
        rw [← h1]
        simp
      have hexp : star w ⬝ᵥ (Qinv *ᵥ w) =
          star u ⬝ᵥ ((Aᴴ * Qinv * A) *ᵥ u) -
          2 * (star (A *ᵥ u) ⬝ᵥ u) -
          2 * (star u ⬝ᵥ (A *ᵥ u)) +
          4 * (star u ⬝ᵥ (Q *ᵥ u)) := by
        simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hQinv_Q_u, star_sub, star_smul,
          dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have h1 : star (A *ᵥ u) ⬝ᵥ (Qinv *ᵥ (A *ᵥ u)) = star u ⬝ᵥ ((Aᴴ * Qinv * A) *ᵥ u) := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        have h2 : star (Q *ᵥ u) ⬝ᵥ (Qinv *ᵥ (A *ᵥ u)) = star u ⬝ᵥ (A *ᵥ u) := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, hQ_herm, Matrix.vecMul_vecMul,
            hQ_mul_Qinv, Matrix.vecMul_one]
        have h3 : star (Q *ᵥ u) ⬝ᵥ u = star u ⬝ᵥ (Q *ᵥ u) := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, hQ_herm]
        simp only [star_ofNat]
        rw [h1, h2, h3]
        ring
      have hexp_re : (star w ⬝ᵥ (Qinv *ᵥ w)).re =
          (star u ⬝ᵥ ((Aᴴ * Qinv * A) *ᵥ u)).re - 4 * (star u ⬝ᵥ (A *ᵥ u)).re +
          4 * (star u ⬝ᵥ (Q *ᵥ u)).re := by
        rw [hexp]
        simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
          Complex.im_ofNat, zero_mul, sub_zero]
        rw [hstar_Au_u]
        ring
      have hpsd_u : 0 ≤ (star u ⬝ᵥ ((A + Aᴴ - Aᴴ * Qinv * A) *ᵥ u)).re :=
        posSemidef_re_nonneg hA_psd u
      have hpsd_exp : (star u ⬝ᵥ ((A + Aᴴ - Aᴴ * Qinv * A) *ᵥ u)).re =
          2 * (star u ⬝ᵥ (A *ᵥ u)).re - (star u ⬝ᵥ ((Aᴴ * Qinv * A) *ᵥ u)).re := by
        simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
          Complex.sub_re, Complex.add_re]
        have hAh : (star u ⬝ᵥ (Aᴴ *ᵥ u)).re = (star u ⬝ᵥ (A *ᵥ u)).re := by
          have : star u ⬝ᵥ (Aᴴ *ᵥ u) = star (A *ᵥ u) ⬝ᵥ u := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
          rw [this, hstar_Au_u]
        rw [hAh]; ring
      linarith
    · set v : Fin m → ℂ := Q *ᵥ u
      set z : Fin m → ℂ := v - (σ : ℂ) • (M *ᵥ u)
      have hz_nn : 0 ≤ (star z ⬝ᵥ (M⁻¹ *ᵥ z)).re := posSemidef_re_nonneg hMinv.posSemidef z
      have hMinv_Mu : M⁻¹ *ᵥ (M *ᵥ u) = u := by
        rw [Matrix.mulVec_mulVec, hMinv_mul_M, Matrix.one_mulVec]
      have hM_herm : Mᴴ = M := hM.isHermitian.eq
      have hQ_herm : Qᴴ = Q := hQ.isHermitian.eq
      have hstar_vu : (star v ⬝ᵥ u).re = (star u ⬝ᵥ v).re := by
        have h1 : star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by simp [dotProduct, mul_comm]
        rw [← h1]; simp
      have hexp : star z ⬝ᵥ (M⁻¹ *ᵥ z) =
          star v ⬝ᵥ (M⁻¹ *ᵥ v) - (σ : ℂ) * (star v ⬝ᵥ u) - (σ : ℂ) * (star u ⬝ᵥ v) +
          (σ : ℂ) ^ 2 * (star u ⬝ᵥ (M *ᵥ u)) := by
        simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, hMinv_Mu, star_sub, star_smul,
          dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          Complex.star_def, Complex.conj_ofReal]
        have h1 : star (M *ᵥ u) ⬝ᵥ (M⁻¹ *ᵥ v) = star u ⬝ᵥ v := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, hM_herm, Matrix.vecMul_vecMul,
            hM_mul_Minv, Matrix.vecMul_one]
        have h2 : star (M *ᵥ u) ⬝ᵥ u = star u ⬝ᵥ (M *ᵥ u) := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, hM_herm]
        rw [h1, h2]; ring
      have hexp_re : (star z ⬝ᵥ (M⁻¹ *ᵥ z)).re =
          (star v ⬝ᵥ (M⁻¹ *ᵥ v)).re - 2 * σ * (star u ⬝ᵥ v).re +
          σ ^ 2 * (star u ⬝ᵥ (M *ᵥ u)).re := by
        rw [hexp]
        have hsq : ((σ : ℂ) ^ 2 * (star u ⬝ᵥ (M *ᵥ u))).re = σ ^ 2 * (star u ⬝ᵥ (M *ᵥ u)).re := by
          rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
        simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, hsq, hstar_vu]
        ring
      have hv_id : star u ⬝ᵥ v = star v ⬝ᵥ (Qinv *ᵥ v) := by
        have h1 : Qinv *ᵥ v = u := by
          simp only [v, Matrix.mulVec_mulVec, hQinv_mul_Q, Matrix.one_mulVec]
        rw [h1]
        have h2 : star v ⬝ᵥ u = star u ⬝ᵥ (Q *ᵥ u) := by
          simp only [v, Matrix.star_mulVec, Matrix.dotProduct_mulVec, hQ_herm]
        exact h2.symm
      have hv_re : (star u ⬝ᵥ v).re =
          (star v ⬝ᵥ v).re + σ⁻¹ * (star v ⬝ᵥ (M⁻¹ *ᵥ v)).re := by
        rw [hv_id]
        simp only [Qinv, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
          dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re]
        have : ((σ : ℂ)⁻¹ * (star v ⬝ᵥ (M⁻¹ *ᵥ v))).re = σ⁻¹ * (star v ⬝ᵥ (M⁻¹ *ᵥ v)).re := by
          rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
        rw [this]
      have hvv_nn : 0 ≤ (star v ⬝ᵥ v).re := by
        simpa [Matrix.one_mulVec] using
          posSemidef_re_nonneg (Matrix.PosDef.one (n := Fin m)).posSemidef v
      have hscaled : (star v ⬝ᵥ (M⁻¹ *ᵥ v)).re ≤ σ * (star u ⬝ᵥ v).re := by
        have h1 : σ⁻¹ * (star v ⬝ᵥ (M⁻¹ *ᵥ v)).re ≤ (star u ⬝ᵥ v).re := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hσ.le
        have hcancel : σ * (σ⁻¹ * (star v ⬝ᵥ (M⁻¹ *ᵥ v)).re) = (star v ⬝ᵥ (M⁻¹ *ᵥ v)).re := by
          field_simp [ne_of_gt hσ]
        linarith
      nlinarith
  refine ⟨hQinv, hA_psd, hvec, ?_⟩
  have htr_re : ∀ B : Matrix (Fin m) (Fin m) ℂ,
      (B.trace).re = ∑ i : Fin m, (star (Pi.single i (1 : ℂ)) ⬝ᵥ (B *ᵥ Pi.single i (1 : ℂ))).re := by
    intro B
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    simp [Matrix.mulVec_single, dotProduct, Pi.single_apply]
  rw [htr_re A, htr_re M, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rcases hvec (Pi.single i 1) with ⟨h1, h2⟩
  linarith

private lemma posDef_det_le_of_sub_posSemidef {m : ℕ} {B G : Matrix (Fin m) (Fin m) ℂ}
    (hB : B.PosDef) (hsub : (G - B).PosSemidef) :
    G.PosDef ∧ 0 < (G.det).re ∧ (B.det).re ≤ (G.det).re := by
  have hG : G.PosDef := by
    have heq : G = B + (G - B) := by abel
    rw [heq]
    exact hB.add_posSemidef hsub
  have hG_det_pos : 0 < (G.det).re := (Complex.lt_def.mp hG.det_pos).1
  set S : Matrix (Fin m) (Fin m) ℂ := CFC.sqrt B
  have hS_sq : S * S = B := by
    have := CFC.sq_sqrt B
    simpa [sq] using this
  have hS_psd : S.PosSemidef := by
    have h0 : (0 : Matrix (Fin m) (Fin m) ℂ) ≤ S := CFC.sqrt_nonneg B
    simpa [Matrix.nonneg_iff_posSemidef] using h0
  have hS_herm : Sᴴ = S := hS_psd.isHermitian.eq
  have hS_unit : IsUnit S.det := by
    have hdet : S.det * S.det = B.det := by rw [← Matrix.det_mul, hS_sq]
    have hBu : IsUnit (S.det * S.det) := hdet.symm ▸ posDef_isUnit_det hB
    exact isUnit_of_mul_isUnit_left hBu
  have hS_inv_herm : (S⁻¹)ᴴ = S⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hS_herm]
  set C : Matrix (Fin m) (Fin m) ℂ := S⁻¹ * G * S⁻¹
  have hC_ge1 : (C - 1).PosSemidef := by
    have heq : C - 1 = (S⁻¹)ᴴ * (G - B) * S⁻¹ := by
      rw [hS_inv_herm]
      have h1 : S⁻¹ * B * S⁻¹ = 1 := by
        rw [← hS_sq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul S hS_unit,
          Matrix.one_mul, Matrix.mul_nonsing_inv S hS_unit]
      calc S⁻¹ * G * S⁻¹ - 1 = S⁻¹ * G * S⁻¹ - S⁻¹ * B * S⁻¹ := by rw [h1]
        _ = S⁻¹ * (G - B) * S⁻¹ := by noncomm_ring
    rw [heq]
    exact hsub.conjTranspose_mul_mul_same S⁻¹
  have hC_herm : C.IsHermitian := by
    have h1 := hC_ge1.isHermitian
    have heq : C = (C - 1) + 1 := by abel
    rw [heq]
    exact h1.add Matrix.isHermitian_one
  have hC_eig_ge1 : ∀ i : Fin m, (1 : ℝ) ≤ hC_herm.eigenvalues i := by
    intro i
    set u : Fin m → ℂ := (hC_herm.eigenvectorBasis i).ofLp
    have hu_norm : star u ⬝ᵥ u = 1 := by
      have h1 : ‖hC_herm.eigenvectorBasis i‖ = 1 := hC_herm.eigenvectorBasis.orthonormal.1 i
      have h2 : @inner ℂ _ _ (hC_herm.eigenvectorBasis i) (hC_herm.eigenvectorBasis i) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, h1]; simp
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
      simpa [u, dotProduct, mul_comm] using h2
    have hCu : C *ᵥ u = (hC_herm.eigenvalues i : ℂ) • u :=
      hC_herm.mulVec_eigenvectorBasis i
    have hnn := posSemidef_re_nonneg hC_ge1 u
    simp only [Matrix.sub_mulVec, hCu, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hu_norm, mul_one, Complex.sub_re, Complex.ofReal_re, Complex.one_re] at hnn
    linarith
  have hC_det_eq : C.det = ∏ i : Fin m, (hC_herm.eigenvalues i : ℂ) := hC_herm.det_eq_prod_eigenvalues
  have hC_det_re : 1 ≤ (C.det).re := by
    rw [hC_det_eq, ← Complex.ofReal_prod, Complex.ofReal_re]
    clear hC_det_eq
    induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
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
    have h1 : G.det = S.det * C.det * S.det := by
      rw [hGC, Matrix.det_mul, Matrix.det_mul]
    have h2 : B.det = S.det * S.det := by
      rw [← hS_sq, Matrix.det_mul]
    rw [h1, h2]; ring
  have hdet_le : (B.det).re ≤ (G.det).re := by
    rw [hG_det_eq, Complex.mul_re, hB_det_im, hC_det_im]
    nlinarith
  exact ⟨hG, hG_det_pos, hdet_le⟩

private lemma matrix_det_comparison (m : ℕ) (R G : Matrix (Fin m) (Fin m) ℂ)
    (hR : (Rᴴ * R).PosDef) (hsub : (G - Rᴴ * R).PosSemidef) :
    G.PosDef ∧ 0 < (G.det).re ∧ ‖R.det‖ ^ 2 ≤ (G.det).re ∧
    -(1 / 2 : ℝ) * Real.log (G.det).re ≤ -Real.log ‖R.det‖ := by
  rcases posDef_det_le_of_sub_posSemidef hR hsub with ⟨hG, hG_pos, hdet_le⟩
  have hR_det_eq : ((Rᴴ * R).det).re = ‖R.det‖ ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hR_det_eq] at hdet_le
  have hR_det_pos : 0 < ‖R.det‖ := by
    have hpos : 0 < ‖R.det‖ ^ 2 := by
      have := (Complex.lt_def.mp hR.det_pos).1
      rwa [hR_det_eq] at this
    by_contra hle
    push Not at hle
    have h0 : ‖R.det‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at hpos; norm_num at hpos
  have hlog : -(1 / 2 : ℝ) * Real.log (G.det).re ≤ -Real.log ‖R.det‖ := by
    have h1 : Real.log (‖R.det‖ ^ 2) ≤ Real.log (G.det).re :=
      Real.log_le_log (sq_pos_of_pos hR_det_pos) hdet_le
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  exact ⟨hG, hG_pos, hdet_le, hlog⟩

private lemma common_dc_obstruction (f : ℝ → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hcont : ContinuousAt f 0) (hf0 : 0 < f 0) (hf1 : f 0 < 1) :
    ¬ IntegrableOn (fun ω => -Real.log (f ω) / ω ^ 2) (Ioc 0 ε) := by
  intro hint
  let m : ℝ := (1 + f 0) / 2
  have hm_lt1 : m < 1 := by simp only [m]; linarith
  have hm_gt : f 0 < m := by simp only [m]; linarith
  have hball : ∀ᶠ ω in nhds (0 : ℝ), 0 < f ω ∧ f ω < m :=
    (hcont.eventually (Ioi_mem_nhds hf0)).and (hcont.eventually (Iio_mem_nhds hm_gt))
  rcases Metric.eventually_nhds_iff.mp hball with ⟨r, hr_pos, hr⟩
  set δ : ℝ := min ε (r / 2)
  have hδ_pos : 0 < δ := lt_min hε (half_pos hr_pos)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  set c : ℝ := -Real.log m
  have hc_pos : 0 < c := by
    have : Real.log m < 0 := Real.log_neg (by linarith) hm_lt1
    linarith
  have hint_δ : IntegrableOn (fun ω => -Real.log (f ω) / ω ^ 2) (Ioc 0 δ) :=
    hint.mono_set (Ioc_subset_Ioc_right hδ_le_ε)
  set I : ℝ := ∫ ω in Ioc 0 δ, (-Real.log (f ω) / ω ^ 2)
  have hI_bound : ∀ t : ℝ, 0 < t → t < δ → c * (1 / t - 1 / δ) ≤ I := by
    intro t ht_pos ht_lt
    have hsub : Ioc t δ ⊆ Ioc 0 δ := Ioc_subset_Ioc_left ht_pos.le
    have hnonneg : ∀ ω ∈ Ioc 0 δ, 0 ≤ -Real.log (f ω) / ω ^ 2 := by
      intro ω hω
      have hdist : dist ω 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hω.1]
        have : δ ≤ r / 2 := min_le_right _ _
        linarith [hω.2]
      rcases hr hdist with ⟨hpos, hlt⟩
      have hlog : Real.log (f ω) ≤ 0 := Real.log_nonpos hpos.le (le_trans hlt.le hm_lt1.le)
      exact div_nonneg (by linarith) (sq_nonneg ω)
    have h1 : ∫ ω in Ioc t δ, (-Real.log (f ω) / ω ^ 2) ≤ I :=
      setIntegral_mono_set hint_δ (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg)
        (Eventually.of_forall hsub)
    have h2 : ∫ ω in Ioc t δ, (c / ω ^ 2) ≤ ∫ ω in Ioc t δ, (-Real.log (f ω) / ω ^ 2) := by
      refine setIntegral_mono_on ?_ (hint_δ.mono_set hsub) measurableSet_Ioc ?_
      · exact (continuousOn_const.div (continuousOn_id.pow 2)
          (fun ω hω => ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le ht_pos hω.1)))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · intro ω hω
        have hdist : dist ω 0 < r := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (lt_trans ht_pos hω.1)]
          have : δ ≤ r / 2 := min_le_right _ _
          linarith [hω.2]
        rcases hr hdist with ⟨hpos, hlt⟩
        have hlog : Real.log (f ω) ≤ Real.log m := Real.log_le_log hpos hlt.le
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg ω)
    have h3 : ∫ ω in Ioc t δ, (c / ω ^ 2) = c * (1 / t - 1 / δ) := by
      rw [← intervalIntegral.integral_of_le ht_lt.le]
      have hftc : ∫ ω in t..δ, (c / ω ^ 2) = (-c / δ) - (-c / t) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ω => -c / ω) ?_ ?_
        · intro ω hω
          rw [Set.uIcc_of_le ht_lt.le] at hω
          have hωne : ω ≠ 0 := ne_of_gt (lt_of_lt_of_le ht_pos hω.1)
          have hd := (hasDerivAt_inv hωne).const_mul (-c)
          have hfun : (fun s : ℝ => -c * s⁻¹) = (fun s : ℝ => -c / s) := by
            ext s; rw [div_eq_mul_inv]
          rw [hfun] at hd
          convert hd using 1
          field_simp [hωne]
        · exact (continuousOn_const.div (continuousOn_id.pow 2)
            (fun ω hω => ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le ht_pos hω.1)))).intervalIntegrable_of_Icc ht_lt.le
      rw [hftc]; ring
    linarith
  set M : ℝ := max 1 ((|I| + 1) / c + 1 / δ)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set t : ℝ := min (δ / 2) (1 / (M + 1))
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (one_div_pos.mpr (by linarith))
  have ht_lt : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have h1t : M + 1 ≤ 1 / t := by
    have hle : t ≤ 1 / (M + 1) := min_le_right _ _
    rw [le_div_iff₀ ht_pos]
    have := (le_div_iff₀ (show 0 < M + 1 by linarith)).mp hle
    linarith
  have hcontra := hI_bound t ht_pos ht_lt
  have hM_ge : (|I| + 1) / c + 1 / δ ≤ M := le_max_right _ _
  have hI_le : I ≤ |I| := le_abs_self I
  have hstep : |I| + 1 + c ≤ c * (1 / t - 1 / δ) := by
    have hdiff : (|I| + 1) / c + 1 ≤ 1 / t - 1 / δ := by linarith
    have := mul_le_mul_of_nonneg_left hdiff hc_pos.le
    have hcancel : c * ((|I| + 1) / c + 1) = |I| + 1 + c := by field_simp [ne_of_gt hc_pos]
    linarith
  linarith

private lemma static_shunt_witness :
    ‖((-1 : ℂ) / (1 + 2 * (-Complex.I))) * ((-1 : ℂ) / (1 + 2 * (0 : ℂ))) *
      ((-1 : ℂ) / (1 + 2 * Complex.I))‖ = 1 / 5 := by
  have h1 : (1 : ℂ) + 2 * (-Complex.I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have h2 : (1 : ℂ) + 2 * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have hprod : ((-1 : ℂ) / (1 + 2 * (-Complex.I))) * ((-1 : ℂ) / (1 + 2 * (0 : ℂ))) *
      ((-1 : ℂ) / (1 + 2 * Complex.I)) = -(1 / 5 : ℂ) := by
    have hdenom : ((1 : ℂ) + 2 * (-Complex.I)) * (1 + 2 * Complex.I) = 5 := by
      have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -4 * hi2
    have h0 : (1 : ℂ) + 2 * (0 : ℂ) = 1 := by norm_num
    rw [h0, div_one]
    have hcalc : (-1 : ℂ) / (1 + 2 * -Complex.I) * -1 * (-1 / (1 + 2 * Complex.I)) =
        -(1 / ((1 + 2 * -Complex.I) * (1 + 2 * Complex.I))) := by
      field_simp [h1, h2]
    rw [hcalc, hdenom]
  rw [hprod, norm_neg]
  norm_num

public theorem t04_matrix_storage_and_common_dc_obstruction :
    (∀ (m : ℕ) (M R : Matrix (Fin m) (Fin m) ℂ) (σ : ℝ),
      0 < σ → M.PosDef →
      let A := (1 : Matrix (Fin m) (Fin m) ℂ) + R
      let Qinv := (1 : Matrix (Fin m) (Fin m) ℂ) + ((σ : ℂ)⁻¹) • M⁻¹
      let Q := Qinv⁻¹
      ((1 : Matrix (Fin m) (Fin m) ℂ) - Rᴴ * R - ((σ : ℂ)⁻¹) • (Aᴴ * M⁻¹ * A)).PosSemidef →
      Qinv.PosDef ∧
      (A + Aᴴ - Aᴴ * Qinv * A).PosSemidef ∧
      (∀ u : Fin m → ℂ,
        (star u ⬝ᵥ (A *ᵥ u)).re ≤ 2 * (star u ⬝ᵥ (Q *ᵥ u)).re ∧
        (star u ⬝ᵥ (Q *ᵥ u)).re ≤ σ * (star u ⬝ᵥ (M *ᵥ u)).re) ∧
      (A.trace).re ≤ 2 * σ * (M.trace).re) ∧
    (∀ (m : ℕ) (R G : Matrix (Fin m) (Fin m) ℂ),
      (Rᴴ * R).PosDef → (G - Rᴴ * R).PosSemidef →
      G.PosDef ∧ 0 < (G.det).re ∧ ‖R.det‖ ^ 2 ≤ (G.det).re ∧
      -(1 / 2 : ℝ) * Real.log (G.det).re ≤ -Real.log ‖R.det‖) ∧
    (∀ (f : ℝ → ℝ) (ε : ℝ),
      0 < ε → ContinuousAt f 0 → 0 < f 0 → f 0 < 1 →
      ¬ MeasureTheory.IntegrableOn (fun ω => -Real.log (f ω) / ω ^ 2) (Set.Ioc 0 ε)) ∧
    ‖((-1 : ℂ) / (1 + 2 * (-Complex.I))) * ((-1 : ℂ) / (1 + 2 * (0 : ℂ))) *
      ((-1 : ℂ) / (1 + 2 * Complex.I))‖ = 1 / 5 :=
  ⟨matrix_storage_completion, matrix_det_comparison, common_dc_obstruction, static_shunt_witness⟩

end CausalLimits
