-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Standalone proof of `WaterFilling.exact_pulse_energy_infimum_and_outer_schur`

Self-contained pure-Mathlib proof of the sole Palomar comparison target
`WaterFilling.exact_pulse_energy_infimum_and_outer_schur`, matching
`RegistryChallenge.lean` declaration-for-declaration with zero custom axioms,
zero interface structures, and zero open proofs.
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

end WaterFilling

namespace WaterFilling

private lemma t07_pointwise (W u lam g : ℝ) (hW : 0 ≤ W) (hu : 0 < u) (hlam : 0 < lam) (hg : 0 ≤ g) :
    min W (lam / u ^ 2) + lam * max 0 (Real.log (u ^ 2 * W / lam)) / u ^ 2 ≤
      W * Real.exp (-(2 * g)) + 2 * lam * g / u ^ 2 := by
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
  by_cases hW0 : W = 0
  · subst hW0
    simp only [mul_zero, zero_div, Real.log_zero, max_self, zero_mul, add_zero, zero_add]
    rw [min_eq_left (by positivity : 0 ≤ lam / u ^ 2)]
    positivity
  · have hWpos : 0 < W := lt_of_le_of_ne hW (Ne.symm hW0)
    by_cases hle : u ^ 2 * W ≤ lam
    · have hmin : min W (lam / u ^ 2) = W := min_eq_left ((le_div_iff₀ hu2).mpr (by linarith only [hle]))
      have harg_le1 : u ^ 2 * W / lam ≤ 1 := (div_le_one hlam).mpr hle
      have hlog_le0 : Real.log (u ^ 2 * W / lam) ≤ 0 :=
        Real.log_nonpos (by positivity) harg_le1
      rw [hmin, max_eq_left hlog_le0, mul_zero, zero_div, add_zero]
      have hexp : 1 - 2 * g ≤ Real.exp (-(2 * g)) := by
        have := Real.add_one_le_exp (-(2 * g)); linarith only [this]
      have h1 : W * (1 - 2 * g) ≤ W * Real.exp (-(2 * g)) := mul_le_mul_of_nonneg_left hexp hW
      have h2 : W ≤ lam / u ^ 2 := (le_div_iff₀ hu2).mpr (by linarith only [hle])
      have h3 : 2 * g * W ≤ 2 * g * (lam / u ^ 2) := mul_le_mul_of_nonneg_left h2 (by linarith only [hg])
      have h4 : 2 * g * (lam / u ^ 2) = 2 * lam * g / u ^ 2 := by ring
      linarith only [h1, h3, h4]
    · push Not at hle
      have hgt1 : 1 < u ^ 2 * W / lam := (one_lt_div hlam).mpr hle
      have hlog_pos : 0 < Real.log (u ^ 2 * W / lam) := Real.log_pos hgt1
      have hmin : min W (lam / u ^ 2) = lam / u ^ 2 :=
        min_eq_right (le_of_lt ((div_lt_iff₀ hu2).mpr (by linarith only [hle])))
      rw [hmin, max_eq_right (le_of_lt hlog_pos)]
      set gstar : ℝ := Real.log (u ^ 2 * W / lam) / 2
      have hW_eq : W * Real.exp (-(2 * g)) = (lam / u ^ 2) * Real.exp (2 * (gstar - g)) := by
        have hexp_gstar : Real.exp (2 * gstar) = u ^ 2 * W / lam := by
          dsimp only [gstar]
          rw [show 2 * (Real.log (u ^ 2 * W / lam) / 2) = Real.log (u ^ 2 * W / lam) by ring,
            Real.exp_log (by positivity)]
        have hsplit : Real.exp (2 * (gstar - g)) = Real.exp (2 * gstar) * Real.exp (-(2 * g)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit, hexp_gstar]
        field_simp [ne_of_gt hlam, ne_of_gt hu2]
      rw [hW_eq]
      have hexp_lb : 1 + 2 * (gstar - g) ≤ Real.exp (2 * (gstar - g)) := by
        have := Real.add_one_le_exp (2 * (gstar - g)); linarith only [this]
      have hmul := mul_le_mul_of_nonneg_left hexp_lb (by positivity : 0 ≤ lam / u ^ 2)
      have hlin : (lam / u ^ 2) * (1 + 2 * (gstar - g)) + 2 * lam * g / u ^ 2 =
          lam / u ^ 2 + lam * Real.log (u ^ 2 * W / lam) / u ^ 2 := by
        dsimp only [gstar]; ring
      linarith only [hmul, hlin]

private lemma t07_atten_eq_min (W : ℝ → ℝ) (lam u : ℝ) (hW : 0 ≤ W u) (hu : 0 < u) (hlam : 0 < lam) :
    W u * Real.exp (-(2 * waterFillAtten W lam u)) = min (W u) (lam / u ^ 2) := by
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
  unfold waterFillAtten
  by_cases hle : u ^ 2 * W u ≤ lam
  · have harg : u ^ 2 * W u / lam ≤ 1 := (div_le_one hlam).mpr hle
    have hlog : Real.log (u ^ 2 * W u / lam) ≤ 0 := Real.log_nonpos (by positivity) harg
    rw [max_eq_left hlog, zero_div, mul_zero, neg_zero, Real.exp_zero, mul_one,
      min_eq_left ((le_div_iff₀ hu2).mpr (by linarith only [hle]))]
  · push Not at hle
    have hgt1 : 1 < u ^ 2 * W u / lam := (one_lt_div hlam).mpr hle
    have hlog : 0 < Real.log (u ^ 2 * W u / lam) := Real.log_pos hgt1
    rw [max_eq_right (le_of_lt hlog),
      show -(2 * (Real.log (u ^ 2 * W u / lam) / 2)) = -Real.log (u ^ 2 * W u / lam) by ring,
      Real.exp_neg, Real.exp_log (by positivity),
      min_eq_right (le_of_lt ((div_lt_iff₀ hu2).mpr (by linarith only [hle])))]
    have hWpos : 0 < W u := by nlinarith only [hle, hlam, hu2]
    field_simp [ne_of_gt hlam, ne_of_gt hu2, ne_of_gt hWpos]

private lemma t07_max_log_le_self (x : ℝ) (hx : 0 ≤ x) : max 0 (Real.log x) ≤ x := by
  apply max_le hx
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    linarith [Real.log_le_sub_one_of_pos hxpos]

private lemma t07_atten_div_u2_le (W : ℝ → ℝ) (lam u : ℝ) (hW : 0 ≤ W u) (hu : 0 < u) (hlam : 0 < lam) :
    0 ≤ waterFillAtten W lam u / u ^ 2 ∧
    waterFillAtten W lam u / u ^ 2 ≤ W u / (2 * lam) := by
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
  unfold waterFillAtten
  refine ⟨by positivity, ?_⟩
  have h1 := t07_max_log_le_self (u ^ 2 * W u / lam) (by positivity)
  have h2 : max 0 (Real.log (u ^ 2 * W u / lam)) / 2 / u ^ 2 ≤ (u ^ 2 * W u / lam) / 2 / u ^ 2 := by
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 (by norm_num)) (le_of_lt hu2)
  have h3 : (u ^ 2 * W u / lam) / 2 / u ^ 2 = W u / (2 * lam) := by
    field_simp [ne_of_gt hu2, ne_of_gt hlam]
  linarith only [h2, h3]

private lemma t07_atten_integrable (W : ℝ → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hW_meas : Measurable W) (hW_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ W u)
    (hW_int : MeasureTheory.IntegrableOn W (Set.Ioi 0)) :
    MeasureTheory.IntegrableOn (fun u => waterFillAtten W lam u / u ^ 2) (Set.Ioi 0) := by
  have hdom : MeasureTheory.IntegrableOn (fun u => W u / (2 * lam)) (Set.Ioi 0) :=
    hW_int.div_const (2 * lam)
  refine hdom.mono' ?_ ?_
  · have hm : Measurable (fun u => waterFillAtten W lam u / u ^ 2) := by
      unfold waterFillAtten
      fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have ⟨h0, hle⟩ := t07_atten_div_u2_le W lam u (hW_nn u hu) hu hlam
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hle

private lemma t07_budget_continuousOn (W : ℝ → ℝ)
    (hW_meas : Measurable W) (hW_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ W u)
    (hW_int : MeasureTheory.IntegrableOn W (Set.Ioi 0)) :
    ContinuousOn (waterFillBudget W) (Set.Ioi 0) := by
  intro lam₀ hlam₀
  have hlam₀_pos : 0 < lam₀ := hlam₀
  have hnhds : Set.Ioi (lam₀ / 2) ∈ nhdsWithin lam₀ (Set.Ioi 0) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith))
  have hcont_sub : ContinuousOn (waterFillBudget W) (Set.Ioi (lam₀ / 2)) := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun u => W u / lam₀) ?_ ?_ (hW_int.div_const lam₀) ?_
    · intro lam _
      have hm : Measurable (fun u => waterFillAtten W lam u / u ^ 2) := by
        unfold waterFillAtten; fun_prop
      exact hm.aestronglyMeasurable
    · intro lam hlam
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hlam_pos : 0 < lam := lt_trans (by linarith) hlam
      have ⟨h0, hle⟩ := t07_atten_div_u2_le W lam u (hW_nn u hu) hu hlam_pos
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      refine le_trans hle ?_
      have h2lam : lam₀ ≤ 2 * lam := by linarith only [hlam.out]
      exact div_le_div_of_nonneg_left (hW_nn u hu) hlam₀_pos h2lam
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      intro lam hlam
      have hlam_pos : 0 < lam := lt_trans (by linarith) hlam
      unfold waterFillAtten
      by_cases hWu : W u = 0
      · have hconst : (fun l => max 0 (Real.log (u ^ 2 * W u / l)) / 2 / u ^ 2) = fun _ => 0 := by
          funext l; simp [hWu]
        rw [hconst]; exact continuousWithinAt_const
      · have hu0 : 0 < u := hu
        have hWpos : 0 < W u := lt_of_le_of_ne (hW_nn u hu) (Ne.symm hWu)
        have harg_ne : u ^ 2 * W u / lam ≠ 0 := ne_of_gt (by positivity)
        have hdiv : ContinuousAt (fun l => u ^ 2 * W u / l) lam :=
          continuousAt_const.div continuousAt_id (ne_of_gt hlam_pos)
        have hlog : ContinuousAt (fun l => Real.log (u ^ 2 * W u / l)) lam :=
          (Real.continuousAt_log harg_ne).comp hdiv
        exact ContinuousAt.continuousWithinAt
          (((continuousAt_const.max hlog).div_const 2).div_const (u ^ 2))
  exact (hcont_sub lam₀ (by show lam₀ / 2 < lam₀; linarith)).mono_of_mem_nhdsWithin hnhds

private lemma t07_exists_unique_lambda (W : ℝ → ℝ) (τ : ℝ)
    (hτ : 0 < τ) (hW_meas : Measurable W) (hW_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ W u)
    (hW_int : MeasureTheory.IntegrableOn W (Set.Ioi 0))
    (hW_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), W u) :
    ∃! lam : ℝ, 0 < lam ∧ waterFillBudget W lam = Real.pi * τ := by
  have hpiτ : 0 < Real.pi * τ := mul_pos Real.pi_pos hτ
  -- Upper bound: choose lam_hi large enough that waterFillBudget W lam_hi < π τ
  set I_W : ℝ := ∫ u in Set.Ioi (0 : ℝ), W u
  set lam_hi : ℝ := I_W / (Real.pi * τ) + 1
  have hlam_hi_pos : 0 < lam_hi := by dsimp only [lam_hi]; positivity
  have hhi_lt : waterFillBudget W lam_hi < Real.pi * τ := by
    have hle : waterFillBudget W lam_hi ≤ I_W / (2 * lam_hi) := by
      unfold waterFillBudget
      calc ∫ u in Set.Ioi (0 : ℝ), waterFillAtten W lam_hi u / u ^ 2
          ≤ ∫ u in Set.Ioi (0 : ℝ), W u / (2 * lam_hi) := by
            refine MeasureTheory.setIntegral_mono_on
              (t07_atten_integrable W lam_hi hlam_hi_pos hW_meas hW_nn hW_int)
              (hW_int.div_const (2 * lam_hi)) measurableSet_Ioi fun u hu =>
              (t07_atten_div_u2_le W lam_hi u (hW_nn u hu) hu hlam_hi_pos).2
        _ = I_W / (2 * lam_hi) := by rw [MeasureTheory.integral_div]
    have hlt2 : I_W / (2 * lam_hi) < Real.pi * τ := by
      rw [div_lt_iff₀ (by linarith only [hlam_hi_pos])]
      have h1 : I_W < Real.pi * τ * lam_hi := by
        dsimp only [lam_hi]
        have : Real.pi * τ * (I_W / (Real.pi * τ) + 1) = I_W + Real.pi * τ := by
          field_simp [ne_of_gt hpiτ]
        linarith only [this, hpiτ]
      nlinarith only [h1, hpiτ, hlam_hi_pos]
    linarith only [hle, hlt2]
  -- Lower bound: find positive-measure compact slice where u ∈ [1/(n+1), n+1] and W u ≥ 1/(n+1)
  have hsupp_pos : 0 < MeasureTheory.volume (Function.support W ∩ Set.Ioi 0) := by
    have hnn_ae : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi 0)] W := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      exact hW_nn u hu
    exact (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn_ae hW_int).mp hW_pos
  let En : ℕ → Set ℝ := fun n =>
    {u : ℝ | 1 / ((n : ℝ) + 1) ≤ u ∧ u ≤ (n : ℝ) + 1 ∧ 1 / ((n : ℝ) + 1) ≤ W u}
  have hsub_union : Function.support W ∩ Set.Ioi 0 ⊆ ⋃ n : ℕ, En n := by
    intro u ⟨huW, hu0⟩
    have hW_u_pos : 0 < W u := lt_of_le_of_ne (hW_nn u hu0) (Ne.symm huW)
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt u
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (1 / u)
    obtain ⟨n₃, hn₃⟩ := exists_nat_gt (1 / W u)
    let n : ℕ := max n₁ (max n₂ n₃)
    refine Set.mem_iUnion.mpr ⟨n, ?_, ?_, ?_⟩
    · have h2 : 1 / u < (n : ℝ) + 1 := by
        have : (n₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left n₂ n₃) (le_max_right n₁ _)
        linarith only [hn₂, this]
      rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
      rw [div_lt_iff₀ hu0] at h2
      linarith only [h2]
    · have : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left n₁ (max n₂ n₃)
      linarith only [hn₁, this]
    · have h3 : 1 / W u < (n : ℝ) + 1 := by
        have : (n₃ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right n₂ n₃) (le_max_right n₁ _)
        linarith only [hn₃, this]
      rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
      rw [div_lt_iff₀ hW_u_pos] at h3
      linarith only [h3]
  have hex_n : ∃ n : ℕ, 0 < MeasureTheory.volume (En n) := by
    by_contra hall
    push Not at hall
    have h0 : ∀ n, MeasureTheory.volume (En n) = 0 := fun n => nonpos_iff_eq_zero.mp (hall n)
    have hU0 : MeasureTheory.volume (⋃ n, En n) = 0 := MeasureTheory.measure_iUnion_null h0
    have hle : MeasureTheory.volume (Function.support W ∩ Set.Ioi 0) ≤
        MeasureTheory.volume (⋃ n, En n) := MeasureTheory.measure_mono hsub_union
    rw [hU0] at hle
    exact not_lt_of_ge hle hsupp_pos
  rcases hex_n with ⟨n, hEn_pos⟩
  have hEn_meas : MeasurableSet (En n) := by
    have h1 : MeasurableSet {u : ℝ | 1 / ((n : ℝ) + 1) ≤ u} := measurableSet_Ici
    have h2 : MeasurableSet {u : ℝ | u ≤ (n : ℝ) + 1} := measurableSet_Iic
    have h3 : MeasurableSet {u : ℝ | 1 / ((n : ℝ) + 1) ≤ W u} := measurableSet_le measurable_const hW_meas
    exact h1.inter (h2.inter h3)
  have hEn_sub_Ioi : En n ⊆ Set.Ioi 0 := fun u hu => lt_of_lt_of_le (by positivity) hu.1
  have hEn_fin : MeasureTheory.volume (En n) < ⊤ := by
    have hsub : En n ⊆ Set.Icc 0 ((n : ℝ) + 1) := fun u hu => ⟨le_of_lt (hEn_sub_Ioi hu), hu.2.1⟩
    exact lt_of_le_of_lt (MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub) (by simp [Real.volume_Icc])
  set vE : ℝ := (MeasureTheory.volume (En n)).toReal
  have hvE_pos : 0 < vE := ENNReal.toReal_pos (ne_of_gt hEn_pos) (ne_of_lt hEn_fin)
  set c₀ : ℝ := (1 / ((n : ℝ) + 1)) ^ 3
  set c₁ : ℝ := 1 / (2 * ((n : ℝ) + 1) ^ 2)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  set lam_lo : ℝ := min (lam_hi / 2) (c₀ * Real.exp (-(2 * Real.pi * τ / (vE * c₁) + 1)))
  have hlam_lo_pos : 0 < lam_lo := lt_min (by linarith) (by positivity)
  have hlam_lo_lt : lam_lo < lam_hi := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hlo_gt : Real.pi * τ < waterFillBudget W lam_lo := by
    have hlam_le_exp : lam_lo ≤ c₀ * Real.exp (-(2 * Real.pi * τ / (vE * c₁) + 1)) := min_le_right _ _
    have hlog_ge : 2 * Real.pi * τ / (vE * c₁) + 1 ≤ Real.log (c₀ / lam_lo) := by
      have h1 : Real.exp (2 * Real.pi * τ / (vE * c₁) + 1) ≤ c₀ / lam_lo := by
        rw [le_div_iff₀ hlam_lo_pos]
        set E := 2 * Real.pi * τ / (vE * c₁) + 1
        have hleE : lam_lo ≤ c₀ * Real.exp (-E) := hlam_le_exp
        have hmul := mul_le_mul_of_nonneg_right hleE (le_of_lt (Real.exp_pos E))
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
        linarith only [hmul]
      rw [← Real.log_exp (2 * Real.pi * τ / (vE * c₁) + 1)]
      exact Real.log_le_log (Real.exp_pos _) h1
    have hpt_lb : ∀ u ∈ En n, c₁ * Real.log (c₀ / lam_lo) ≤ waterFillAtten W lam_lo u / u ^ 2 := by
      intro u hu
      have hu0 : 0 < u := hEn_sub_Ioi hu
      have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu0
      have hc₀_le : c₀ ≤ u ^ 2 * W u := by
        dsimp only [c₀]
        have hinv_nn : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
        have h1 : (1 / ((n : ℝ) + 1)) ^ 2 ≤ u ^ 2 := by nlinarith only [hu.1, hinv_nn]
        have h2 := mul_le_mul h1 hu.2.2 (by positivity) (le_of_lt hu2)
        have h3 : (1 / ((n : ℝ) + 1)) ^ 2 * (1 / ((n : ℝ) + 1)) = (1 / ((n : ℝ) + 1)) ^ 3 := by ring
        linarith only [h2, h3]
      have hlog_le : Real.log (c₀ / lam_lo) ≤ Real.log (u ^ 2 * W u / lam_lo) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hc₀_le (le_of_lt hlam_lo_pos))
      have hlog_pos : 0 ≤ Real.log (c₀ / lam_lo) := by
        have : 0 < 2 * Real.pi * τ / (vE * c₁) := by positivity
        linarith only [hlog_ge, this]
      have hu2_le : u ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith only [hu.2.1, hu0]
      have hc₁_le : c₁ ≤ 1 / (2 * u ^ 2) := by
        dsimp only [c₁]
        exact one_div_le_one_div_of_le (by positivity) (by linarith only [hu2_le])
      unfold waterFillAtten
      have hmax : Real.log (c₀ / lam_lo) ≤ max 0 (Real.log (u ^ 2 * W u / lam_lo)) :=
        le_trans hlog_le (le_max_right _ _)
      calc c₁ * Real.log (c₀ / lam_lo)
          ≤ (1 / (2 * u ^ 2)) * max 0 (Real.log (u ^ 2 * W u / lam_lo)) :=
            mul_le_mul hc₁_le hmax hlog_pos (by positivity)
        _ = max 0 (Real.log (u ^ 2 * W u / lam_lo)) / 2 / u ^ 2 := by ring
    have hint_lo := t07_atten_integrable W lam_lo hlam_lo_pos hW_meas hW_nn hW_int
    have hset_le : ∫ u in En n, c₁ * Real.log (c₀ / lam_lo) ≤
        ∫ u in En n, waterFillAtten W lam_lo u / u ^ 2 :=
      MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const hEn_fin.ne)
        (hint_lo.mono_set hEn_sub_Ioi) hEn_meas hpt_lb
    have hsub_le : ∫ u in En n, waterFillAtten W lam_lo u / u ^ 2 ≤ waterFillBudget W lam_lo :=
      MeasureTheory.setIntegral_mono_set hint_lo
        (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
            exact (t07_atten_div_u2_le W lam_lo u (hW_nn u hu) hu hlam_lo_pos).1)
        (Filter.Eventually.of_forall hEn_sub_Ioi)
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real] at hset_le
    have hprod : 2 * Real.pi * τ + vE * c₁ ≤ vE * (c₁ * Real.log (c₀ / lam_lo)) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_ge (mul_nonneg (le_of_lt hvE_pos) (le_of_lt hc₁_pos))
      have hsimp : vE * c₁ * (2 * Real.pi * τ / (vE * c₁) + 1) = 2 * Real.pi * τ + vE * c₁ := by
        field_simp [ne_of_gt hvE_pos, ne_of_gt hc₁_pos]
      linarith only [hmul, hsimp]
    have hvEc₁ : 0 < vE * c₁ := mul_pos hvE_pos hc₁_pos
    linarith only [hset_le, hsub_le, hprod, hvEc₁, hpiτ]
  -- IVT gives existence
  have hcont : ContinuousOn (waterFillBudget W) (Set.Icc lam_lo lam_hi) :=
    (t07_budget_continuousOn W hW_meas hW_nn hW_int).mono fun l hl => lt_of_lt_of_le hlam_lo_pos hl.1
  have hmem : Real.pi * τ ∈ Set.Icc (waterFillBudget W lam_hi) (waterFillBudget W lam_lo) :=
    ⟨le_of_lt hhi_lt, le_of_lt hlo_gt⟩
  rcases intermediate_value_Icc' (le_of_lt hlam_lo_lt) hcont hmem with ⟨lam, hlam_icc, hlam_eq⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam_lo_pos hlam_icc.1
  refine ⟨lam, ⟨hlam_pos, hlam_eq⟩, ?_⟩
  -- Uniqueness via strict monotonicity where budget > 0
  rintro lam' ⟨hlam'_pos, hlam'_eq⟩
  by_contra hne
  have hstrict : ∀ a b : ℝ, 0 < a → a < b → waterFillBudget W b = Real.pi * τ →
      waterFillBudget W b < waterFillBudget W a := by
    intro a b ha hab hb_eq
    have hint_a := t07_atten_integrable W a ha hW_meas hW_nn hW_int
    have hint_b := t07_atten_integrable W b (lt_trans ha hab) hW_meas hW_nn hW_int
    have hdiff_nn : ∀ u ∈ Set.Ioi (0 : ℝ),
        0 ≤ waterFillAtten W a u / u ^ 2 - waterFillAtten W b u / u ^ 2 := by
      intro u hu
      have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
      have hW_u : 0 ≤ W u := hW_nn u hu
      unfold waterFillAtten
      have harg_le : u ^ 2 * W u / b ≤ u ^ 2 * W u / a :=
        div_le_div_of_nonneg_left (by positivity) ha (le_of_lt hab)
      have hlog_le : max 0 (Real.log (u ^ 2 * W u / b)) ≤ max 0 (Real.log (u ^ 2 * W u / a)) := by
        apply max_le (le_max_left _ _)
        by_cases hWu : W u = 0
        · simp [hWu]
        · have hWpos : 0 < W u := lt_of_le_of_ne hW_u (Ne.symm hWu)
          have hb_pos : 0 < b := lt_trans ha hab
          exact le_trans (Real.log_le_log (by positivity) harg_le) (le_max_right _ _)
      have hdiv_le : max 0 (Real.log (u ^ 2 * W u / b)) / 2 / u ^ 2 ≤
          max 0 (Real.log (u ^ 2 * W u / a)) / 2 / u ^ 2 :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlog_le (by norm_num)) (le_of_lt hu2)
      linarith only [hdiv_le]
    rw [← sub_pos]
    unfold waterFillBudget
    rw [← MeasureTheory.integral_sub hint_a hint_b]
    have hdiff_nn_ae : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi 0)]
        (fun u => waterFillAtten W a u / u ^ 2 - waterFillAtten W b u / u ^ 2) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      exact hdiff_nn u hu
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hdiff_nn_ae (hint_a.sub hint_b)]
    have hb_supp : 0 < MeasureTheory.volume
        (Function.support (fun u => waterFillAtten W b u / u ^ 2) ∩ Set.Ioi 0) := by
      have hnn_b : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi 0)] (fun u => waterFillAtten W b u / u ^ 2) := by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
        exact (t07_atten_div_u2_le W b u (hW_nn u hu) hu (lt_trans ha hab)).1
      rw [← MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn_b hint_b]
      change 0 < waterFillBudget W b
      rw [hb_eq]; exact hpiτ
    have hsub : Function.support (fun u => waterFillAtten W b u / u ^ 2) ∩ Set.Ioi 0 ⊆
        Function.support (fun u => waterFillAtten W a u / u ^ 2 - waterFillAtten W b u / u ^ 2) ∩ Set.Ioi 0 := by
      intro u ⟨hu_supp, hu0⟩
      refine ⟨?_, hu0⟩
      have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu0
      have hb_pos : 0 < waterFillAtten W b u / u ^ 2 :=
        lt_of_le_of_ne (t07_atten_div_u2_le W b u (hW_nn u hu0) hu0 (lt_trans ha hab)).1 (Ne.symm hu_supp)
      have hlogb_pos : 0 < Real.log (u ^ 2 * W u / b) := by
        by_contra hle; push Not at hle
        have h0 : waterFillAtten W b u / u ^ 2 = 0 := by
          unfold waterFillAtten; rw [max_eq_left hle]; simp
        linarith only [hb_pos, h0]
      have hWpos : 0 < W u := by
        by_contra h0
        have : W u = 0 := le_antisymm (not_lt.mp h0) (hW_nn u hu0)
        rw [this, mul_zero, zero_div, Real.log_zero] at hlogb_pos
        linarith only [hlogb_pos]
      have hb_pos : 0 < b := lt_trans ha hab
      have harg_lt : u ^ 2 * W u / b < u ^ 2 * W u / a :=
        div_lt_div_of_pos_left (by positivity) ha hab
      have hlog_lt : Real.log (u ^ 2 * W u / b) < Real.log (u ^ 2 * W u / a) :=
        Real.log_lt_log (by positivity) harg_lt
      have hlt : waterFillAtten W b u / u ^ 2 < waterFillAtten W a u / u ^ 2 := by
        unfold waterFillAtten
        rw [max_eq_right (le_of_lt hlogb_pos), max_eq_right (le_of_lt (lt_trans hlogb_pos hlog_lt))]
        exact div_lt_div_of_pos_right (div_lt_div_of_pos_right hlog_lt (by norm_num)) hu2
      simp only [Function.mem_support, ne_eq]
      linarith only [hlt]
    exact lt_of_lt_of_le hb_supp (MeasureTheory.measure_mono hsub)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hstrict lam' lam hlam'_pos hlt hlam_eq
    linarith only [this, hlam_eq, hlam'_eq]
  · have := hstrict lam lam' hlam_pos hgt hlam'_eq
    linarith only [this, hlam_eq, hlam'_eq]

private lemma t07_schur_kernel_re (s : ℂ) (hs : 0 < s.re) (u : ℝ) :
    (s / (s ^ 2 + (u : ℂ) ^ 2)).re =
      s.re * (Complex.normSq s + u ^ 2) / Complex.normSq (s ^ 2 + (u : ℂ) ^ 2) ∧
    0 < Complex.normSq (s ^ 2 + (u : ℂ) ^ 2) := by
  have hden_ne : s ^ 2 + (u : ℂ) ^ 2 ≠ 0 := by
    intro h0
    have him : (s ^ 2 + (u : ℂ) ^ 2).im = 0 := by rw [h0]; simp
    have hre : (s ^ 2 + (u : ℂ) ^ 2).re = 0 := by rw [h0]; simp
    simp only [Complex.add_im, Complex.add_re, sq, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at him hre
    have hsim : s.im = 0 := by nlinarith only [him, hs]
    nlinarith only [hre, hs, hsim]
  have hnsq_pos : 0 < Complex.normSq (s ^ 2 + (u : ℂ) ^ 2) :=
    Complex.normSq_pos.mpr hden_ne
  refine ⟨?_, hnsq_pos⟩
  rw [Complex.div_re]
  simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
  ring

private lemma t07_schur_kernel_integrable (g : ℝ → ℝ) (s : ℂ) (hs : 0 < s.re)
    (hg_meas : Measurable g) (hg_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ g u)
    (hg_int1 : MeasureTheory.IntegrableOn (fun u => g u / (1 + u ^ 2)) (Set.Ioi 0)) :
    MeasureTheory.IntegrableOn (fun u : ℝ => (s * (g u : ℂ)) / (s ^ 2 + (u : ℂ) ^ 2)) (Set.Ioi 0) := by
  -- Find uniform constant C such that ‖s / (s^2 + u^2)‖ ≤ C / (1 + u^2) for all u ≥ 0
  set R : ℝ := Real.sqrt (2 * (Complex.normSq s + 1))
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hcont_den : ContinuousOn (fun u : ℝ => ‖s ^ 2 + (u : ℂ) ^ 2‖) (Set.Icc 0 R) := by
    fun_prop
  have hne_Icc : (Set.Icc (0 : ℝ) R).Nonempty := ⟨0, le_rfl, hR_nn⟩
  rcases isCompact_Icc.exists_isMinOn hne_Icc hcont_den with ⟨u₀, hu₀, hu₀_min⟩
  have hm_pos : 0 < ‖s ^ 2 + (u₀ : ℂ) ^ 2‖ :=
    norm_pos_iff.mpr (Complex.normSq_pos.mp (t07_schur_kernel_re s hs u₀).2)
  set m₀ : ℝ := ‖s ^ 2 + (u₀ : ℂ) ^ 2‖
  set C : ℝ := ‖s‖ * max ((1 + R ^ 2) / m₀) 2
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine (hg_int1.const_mul C).mono' ?_ ?_
  · have hm : Measurable (fun u : ℝ => (s * (g u : ℂ)) / (s ^ 2 + (u : ℂ) ^ 2)) := by
      fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_nn : 0 ≤ u := le_of_lt hu
    have hg_u : 0 ≤ g u := hg_nn u hu
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg_u]
    have hbound : ‖s‖ / ‖s ^ 2 + (u : ℂ) ^ 2‖ ≤ C / (1 + u ^ 2) := by
      have h1u2 : 0 < 1 + u ^ 2 := by positivity
      have hden_pos : 0 < ‖s ^ 2 + (u : ℂ) ^ 2‖ :=
        norm_pos_iff.mpr (Complex.normSq_pos.mp (t07_schur_kernel_re s hs u).2)
      rw [div_le_div_iff₀ hden_pos h1u2]
      by_cases huR : u ≤ R
      · have hge_m₀ : m₀ ≤ ‖s ^ 2 + (u : ℂ) ^ 2‖ := hu₀_min ⟨hu_nn, huR⟩
        have h1u_le : 1 + u ^ 2 ≤ 1 + R ^ 2 := by nlinarith only [hu_nn, huR]
        have hC_ge : ‖s‖ * ((1 + R ^ 2) / m₀) ≤ C :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
        calc ‖s‖ * (1 + u ^ 2) ≤ ‖s‖ * (1 + R ^ 2) :=
              mul_le_mul_of_nonneg_left h1u_le (norm_nonneg _)
          _ = ‖s‖ * ((1 + R ^ 2) / m₀) * m₀ := by field_simp [ne_of_gt hm_pos]
          _ ≤ C * ‖s ^ 2 + (u : ℂ) ^ 2‖ :=
              mul_le_mul hC_ge hge_m₀ (le_of_lt hm_pos) hC_nn
      · push Not at huR
        have hu2_gt : 2 * (Complex.normSq s + 1) ≤ u ^ 2 := by
          have hns_nn : 0 ≤ Complex.normSq s := Complex.normSq_nonneg s
          have := Real.sq_sqrt (by positivity : 0 ≤ 2 * (Complex.normSq s + 1))
          nlinarith only [huR, hR_nn, this]
        have htri : u ^ 2 - ‖s ^ 2‖ ≤ ‖s ^ 2 + (u : ℂ) ^ 2‖ := by
          have h1 : ‖(u : ℂ) ^ 2‖ - ‖-(s ^ 2)‖ ≤ ‖(u : ℂ) ^ 2 - -(s ^ 2)‖ := norm_sub_norm_le _ _
          have h2 : ‖(u : ℂ) ^ 2‖ = u ^ 2 := by rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          rw [h2, norm_neg, sub_neg_eq_add, add_comm] at h1
          exact h1
        have hns : ‖s ^ 2‖ = Complex.normSq s := by
          rw [norm_pow, Complex.sq_norm]
        have hden_ge : (1 + u ^ 2) / 2 ≤ ‖s ^ 2 + (u : ℂ) ^ 2‖ := by
          rw [hns] at htri; linarith only [htri, hu2_gt]
        have hC_ge : ‖s‖ * 2 ≤ C := mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
        calc ‖s‖ * (1 + u ^ 2) = (‖s‖ * 2) * ((1 + u ^ 2) / 2) := by ring
          _ ≤ C * ‖s ^ 2 + (u : ℂ) ^ 2‖ := mul_le_mul hC_ge hden_ge (by positivity) hC_nn
    calc ‖s‖ * g u / ‖s ^ 2 + (u : ℂ) ^ 2‖
        = (‖s‖ / ‖s ^ 2 + (u : ℂ) ^ 2‖) * g u := by ring
      _ ≤ (C / (1 + u ^ 2)) * g u := mul_le_mul_of_nonneg_right hbound hg_u
      _ = C * (g u / (1 + u ^ 2)) := by ring


private lemma outer_schur_contraction_and_slope
    (g : ℝ → ℝ) (τ : ℝ)
    (hτ : 0 < τ) (hg_meas : Measurable g) (hg_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ g u)
    (hg_int2 : MeasureTheory.IntegrableOn (fun u => g u / u ^ 2) (Set.Ioi 0))
    (hg_eq : (∫ u in Set.Ioi (0 : ℝ), g u / u ^ 2) = Real.pi * τ) :
    (∀ s : ℂ, 0 < s.re → ‖outerSchur g s‖ ≤ 1) ∧
    Filter.Tendsto (fun σ : ℝ => ((outerSchur g (σ : ℂ)).re + 1) / σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * τ)) := by
  have hg_int1 : MeasureTheory.IntegrableOn (fun u => g u / (1 + u ^ 2)) (Set.Ioi 0) := by
    refine hg_int2.mono' (by fun_prop : Measurable (fun u => g u / (1 + u ^ 2))).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hg_u : 0 ≤ g u := hg_nn u hu
    have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left hg_u hu2 (by linarith)
  refine ⟨?_, ?_⟩
  · intro s hs
    unfold outerSchur
    rw [norm_neg, Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have hint := t07_schur_kernel_integrable g s hs hg_meas hg_nn hg_int1
    have hre_mul : (-(2 / (Real.pi : ℂ)) *
          ∫ u in Set.Ioi (0 : ℝ), (s * (g u : ℂ)) / (s ^ 2 + (u : ℂ) ^ 2)).re =
        -(2 / Real.pi) *
          (∫ u in Set.Ioi (0 : ℝ), (s * (g u : ℂ)) / (s ^ 2 + (u : ℂ) ^ 2)).re := by
      have hcoeff : -(2 / (Real.pi : ℂ)) = ((-(2 / Real.pi) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcoeff, Complex.re_ofReal_mul]
    rw [hre_mul, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    have hnonneg : 0 ≤ ∫ u in Set.Ioi (0 : ℝ),
        Complex.reCLM ((s * (g u : ℂ)) / (s ^ 2 + (u : ℂ) ^ 2)) := by
      refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun u hu => ?_
      change 0 ≤ ((s * (g u : ℂ)) / (s ^ 2 + (u : ℂ) ^ 2)).re
      have hrew : (s * (g u : ℂ)) / (s ^ 2 + (u : ℂ) ^ 2) =
          ((g u : ℝ) : ℂ) * (s / (s ^ 2 + (u : ℂ) ^ 2)) := by ring
      rw [hrew, Complex.re_ofReal_mul]
      obtain ⟨hre, hnsq⟩ := t07_schur_kernel_re s hs u
      rw [hre]
      have hg_u : 0 ≤ g u := hg_nn u hu
      have hns : 0 ≤ Complex.normSq s := Complex.normSq_nonneg s
      positivity
    have hpi : 0 < 2 / Real.pi := by positivity
    nlinarith only [hnonneg, hpi]
  · let J : ℝ → ℝ := fun σ => ∫ u in Set.Ioi (0 : ℝ), g u / (σ ^ 2 + u ^ 2)
    have hJ_tendsto : Filter.Tendsto J (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi * τ)) := by
      rw [← hg_eq]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (bound := fun u => g u / u ^ 2) ?_ ?_ hg_int2 ?_
      · refine Filter.Eventually.of_forall fun σ => ?_
        have hm : Measurable (fun u => g u / (σ ^ 2 + u ^ 2)) := by fun_prop
        exact hm.aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun σ => ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
        have hg_u : 0 ≤ g u := hg_nn u hu
        have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_left hg_u hu2 (by nlinarith only [sq_nonneg σ])
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
        have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
        have hcont : ContinuousAt (fun σ : ℝ => g u / (σ ^ 2 + u ^ 2)) 0 :=
          continuousAt_const.div ((continuousAt_id.pow 2).add continuousAt_const) (by positivity)
        have h0 : g u / ((0 : ℝ) ^ 2 + u ^ 2) = g u / u ^ 2 := by simp
        rw [← h0]
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hreal_eq : ∀ σ : ℝ, 0 < σ →
        (outerSchur g (σ : ℂ)).re = -Real.exp (-(2 / Real.pi) * (σ * J σ)) := by
      intro σ hσ
      unfold outerSchur
      have hker : ∀ u : ℝ, ((σ : ℂ) * (g u : ℂ)) / ((σ : ℂ) ^ 2 + (u : ℂ) ^ 2) =
          ((σ * (g u / (σ ^ 2 + u ^ 2)) : ℝ) : ℂ) := by
        intro u; push_cast; ring
      simp_rw [hker]
      have hset_ofReal : (∫ u in Set.Ioi (0 : ℝ), ((σ * (g u / (σ ^ 2 + u ^ 2)) : ℝ) : ℂ)) =
          ((∫ u in Set.Ioi (0 : ℝ), σ * (g u / (σ ^ 2 + u ^ 2)) : ℝ) : ℂ) := integral_ofReal
      rw [hset_ofReal, MeasureTheory.integral_const_mul]
      have harg : -(2 / (Real.pi : ℂ)) * ((σ * J σ : ℝ) : ℂ) =
          ((-(2 / Real.pi) * (σ * J σ) : ℝ) : ℂ) := by push_cast; rfl
      rw [harg, ← Complex.ofReal_exp, ← Complex.ofReal_neg, Complex.ofReal_re]
    have hA_div : Filter.Tendsto (fun σ => (2 / Real.pi) * J σ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * τ)) := by
      have := hJ_tendsto.const_mul (2 / Real.pi)
      convert this using 1
      field_simp [ne_of_gt Real.pi_pos]
    have hA_zero : Filter.Tendsto (fun σ => (2 / Real.pi) * (σ * J σ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hσ0 : Filter.Tendsto (fun σ : ℝ => σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        Filter.tendsto_id.mono_left nhdsWithin_le_nhds
      have h := (hσ0.mul hJ_tendsto).const_mul (2 / Real.pi)
      simpa using h
    have hexp_slope : Filter.Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / x)
        (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
      have hd : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) 1 0 := by
        have h1 : HasDerivAt (fun x : ℝ => -x) (-1) 0 := (hasDerivAt_id 0).neg
        have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-1) 0 := by
          simpa using h1.exp
        simpa using h2.const_sub (1 : ℝ)
      have hslope := hasDerivAt_iff_tendsto_slope.mp hd
      refine hslope.congr fun x => ?_
      simp [slope_def_field]
    have hA_ne0 : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), (2 / Real.pi) * (σ * J σ) ≠ 0 := by
      have hJ_pos : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < J σ :=
        hJ_tendsto.eventually (Ioi_mem_nhds (mul_pos Real.pi_pos hτ))
      filter_upwards [self_mem_nhdsWithin, hJ_pos] with σ hσ hJ
      have hσ0 : 0 < σ := hσ
      exact ne_of_gt (by positivity)
    have hA_nhds : Filter.Tendsto (fun σ => (2 / Real.pi) * (σ * J σ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 ({0}ᶜ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hA_zero hA_ne0
    have hcomp := (hexp_slope.comp hA_nhds).mul hA_div
    rw [one_mul] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hA_ne0] with σ hσ hAne
    have hσ_pos : 0 < σ := hσ
    rw [hreal_eq σ hσ_pos]
    dsimp only [Function.comp_apply]
    have hJne : J σ ≠ 0 := fun h0 => hAne (by simp [h0])
    have hneg : -(2 / Real.pi) * (σ * J σ) = -((2 / Real.pi) * (σ * J σ)) := by ring
    rw [hneg]
    field_simp [hAne, hJne, ne_of_gt hσ_pos, ne_of_gt Real.pi_pos]
    ring

/-- Main standalone comparison theorem: exact variational water-filling minimum,
unique positive multiplier, attainment by `waterFillAtten W lam`, and
right-half-plane contraction and positive real-axis slope of the explicit
reflection formula `outerSchur` (Section 4, Theorem 4.1, Eqs. (4.1)–(4.3)). -/
public theorem exact_pulse_energy_infimum_and_outer_schur :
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
  refine ⟨?_, outer_schur_contraction_and_slope⟩
  intro W τ hτ hW_meas hW_nn hW_int hW_pos
  refine ⟨t07_exists_unique_lambda W τ hτ hW_meas hW_nn hW_int hW_pos, ?_⟩
  intro lam hlam hbud
  have hgStar_meas : Measurable (waterFillAtten W lam) := by
    unfold waterFillAtten; fun_prop
  have hgStar_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ waterFillAtten W lam u := fun u _ =>
    div_nonneg (le_max_left _ _) (by norm_num)
  have hatten_int : MeasureTheory.IntegrableOn (fun u => waterFillAtten W lam u / u ^ 2) (Set.Ioi 0) :=
    t07_atten_integrable W lam hlam hW_meas hW_nn hW_int
  have hbud_eq : (∫ u in Set.Ioi (0 : ℝ), waterFillAtten W lam u / u ^ 2) = Real.pi * τ := hbud
  have hschur := outer_schur_contraction_and_slope (waterFillAtten W lam) τ hτ
    hgStar_meas hgStar_nn hatten_int hbud_eq
  refine ⟨hgStar_meas, hgStar_nn, hatten_int, hbud_eq, ?_, ?_, hschur.1, hschur.2⟩
  · intro g hg_meas hg_nn hg_int hg_le
    have hmin_int : MeasureTheory.IntegrableOn (fun u => min (W u) (lam / u ^ 2)) (Set.Ioi 0) := by
      refine hW_int.mono' (by fun_prop : Measurable (fun u => min (W u) (lam / u ^ 2))).aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have h0 : 0 ≤ min (W u) (lam / u ^ 2) := le_min (hW_nn u hu) (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact min_le_left _ _
    have hWexp_int : MeasureTheory.IntegrableOn (fun u => W u * Real.exp (-(2 * g u))) (Set.Ioi 0) := by
      refine hW_int.mono' (by fun_prop : Measurable (fun u => W u * Real.exp (-(2 * g u)))).aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have h0 : 0 ≤ W u * Real.exp (-(2 * g u)) := mul_nonneg (hW_nn u hu) (le_of_lt (Real.exp_pos _))
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      have hexp1 : Real.exp (-(2 * g u)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hg_nn u hu])
      exact mul_le_of_le_one_right (hW_nn u hu) hexp1
    have h1 : (∫ u in Set.Ioi (0 : ℝ),
          (min (W u) (lam / u ^ 2) + 2 * lam * (waterFillAtten W lam u / u ^ 2))) ≤
        ∫ u in Set.Ioi (0 : ℝ), (W u * Real.exp (-(2 * g u)) + 2 * lam * (g u / u ^ 2)) := by
      refine MeasureTheory.setIntegral_mono_on (hmin_int.add (hatten_int.const_mul (2 * lam)))
        (hWexp_int.add (hg_int.const_mul (2 * lam))) measurableSet_Ioi fun u hu => ?_
      have hpt := t07_pointwise (W u) u lam (g u) (hW_nn u hu) hu hlam (hg_nn u hu)
      have hl : 2 * lam * (waterFillAtten W lam u / u ^ 2) =
          lam * max 0 (Real.log (u ^ 2 * W u / lam)) / u ^ 2 := by
        unfold waterFillAtten; ring
      have hr : 2 * lam * (g u / u ^ 2) = 2 * lam * g u / u ^ 2 := by ring
      linarith only [hpt, hl, hr]
    rw [MeasureTheory.integral_add hmin_int (hatten_int.const_mul (2 * lam)),
      MeasureTheory.integral_add hWexp_int (hg_int.const_mul (2 * lam)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hbud_eq] at h1
    nlinarith only [h1, hg_le, hlam]
  · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    exact t07_atten_eq_min W lam u (hW_nn u hu) hu hlam

end WaterFilling
