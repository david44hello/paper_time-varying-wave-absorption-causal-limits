-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CausalLimits.Core.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace CausalLimits

/-!
# Proof of T09 — Bang--Bang Optimal Control, Unique Root, and Unconstrained Ceiling Convergence
-/

private lemma t09_pointwise_bang_bang (α K κ θ lam : ℝ)
    (_hα : 0 < α) (_hK : 0 < K) (hκ0 : 0 ≤ κ) (hκK : κ ≤ K) :
    2 * α * Real.sin θ ^ 2 - 2 * (α + κ) * Real.sin θ * Real.cos θ +
        2 * κ * lam * Real.cos θ ^ 2 ≤
      2 * α * Real.sin θ ^ 2 - 2 * α * Real.sin θ * Real.cos θ +
        2 * K * max 0 (Real.cos θ * (lam * Real.cos θ - Real.sin θ)) := by
  set x : ℝ := Real.cos θ * (lam * Real.cos θ - Real.sin θ)
  have hlhs : 2 * α * Real.sin θ ^ 2 - 2 * (α + κ) * Real.sin θ * Real.cos θ +
      2 * κ * lam * Real.cos θ ^ 2 =
      2 * α * Real.sin θ ^ 2 - 2 * α * Real.sin θ * Real.cos θ + 2 * κ * x := by
    dsimp only [x]; ring
  rw [hlhs]
  have h1 : κ * x ≤ κ * max 0 x := mul_le_mul_of_nonneg_left (le_max_right 0 x) hκ0
  have h2 : κ * max 0 x ≤ K * max 0 x := mul_le_mul_of_nonneg_right hκK (le_max_left 0 x)
  linarith only [h1, h2]

private lemma t09_off_leg_integral (α p : ℝ) (hα : 0 < α) (hp0 : 0 < p) (hp1 : p < 1) :
    (∫ w in Set.Ioi (1 / p), 1 / (2 * α * w * (w - 1))) = transitZero α p := by
  have h1p : 1 < 1 / p := (one_lt_div hp0).mpr hp1
  let F : ℝ → ℝ := fun w => (1 / (2 * α)) * Real.log (1 - 1 / w)
  have hderiv : ∀ w ∈ Set.Ici (1 / p),
      HasDerivAt F (1 / (2 * α * w * (w - 1))) w := by
    intro w hw
    have hw1 : 1 < w := lt_of_lt_of_le h1p hw
    have hw0 : 0 < w := by linarith only [hw1]
    have harg : 0 < 1 - 1 / w := by
      have : 1 / w < 1 := (div_lt_one hw0).mpr hw1
      linarith only [this]
    have hinv : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / w ^ 2)) w := by
      have := (hasDerivAt_id w).inv (ne_of_gt hw0)
      convert this using 1
      · funext x; simp [one_div]
      · simp [one_div]; ring
    have hsub : HasDerivAt (fun x : ℝ => 1 - 1 / x) (1 / w ^ 2) w := by
      convert hinv.const_sub 1 using 1
      ring
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - 1 / x)) ((1 / w ^ 2) / (1 - 1 / w)) w :=
      hsub.log (ne_of_gt harg)
    convert hlog.const_mul (1 / (2 * α)) using 1
    have hwm1 : w - 1 ≠ 0 := by linarith only [hw1]
    field_simp [ne_of_gt hα, ne_of_gt hw0, hwm1, ne_of_gt harg]
  have hnn : ∀ w ∈ Set.Ioi (1 / p), 0 ≤ 1 / (2 * α * w * (w - 1)) := by
    intro w hw
    have hw1 : 1 < w := lt_trans h1p hw
    have hw0 : 0 < w := by linarith only [hw1]
    have hwm1 : 0 < w - 1 := by linarith only [hw1]
    positivity
  have hinf : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun w : ℝ => 1 - 1 / w) Filter.atTop (nhds 1) := by
      have hinv : Filter.Tendsto (fun w : ℝ => 1 / w) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      simpa using tendsto_const_nhds.sub hinv
    have h2 : Filter.Tendsto (fun w : ℝ => Real.log (1 - 1 / w)) Filter.atTop (nhds 0) := by
      have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      rw [Real.log_one] at hcomp
      exact hcomp
    simpa [F] using h2.const_mul (1 / (2 * α))
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hinf
  rw [hint]
  dsimp only [F, transitZero]
  rw [one_div_one_div]
  ring

private lemma t09_pCrit_pos_le_one (α K : ℝ) (hα : 0 < α) (hK : 0 < K) :
    0 < pCrit α K ∧ pCrit α K ≤ 1 := by
  unfold pCrit
  split_ifs with h
  · constructor
    · positivity
    · rw [div_le_one (by positivity : 0 < (α + K) ^ 2)]
      nlinarith only [sq_nonneg (α - K)]
  · exact ⟨zero_lt_one, le_rfl⟩

private lemma t09_pruferQuad_pos (α K p w : ℝ) (hα : 0 < α) (hK : 0 < K)
    (hp0 : 0 < p) (hp : p < pCrit α K) (hw : w ≤ 1 / p) :
    0 < pruferQuad α K p w := by
  unfold pruferQuad
  by_cases hKa : K < α
  · have hpc : pCrit α K = 4 * α * K / (α + K) ^ 2 := by simp [pCrit, hKa]
    rw [hpc] at hp
    have hdisc : (α + K) ^ 2 / (4 * α) < K / p := by
      rw [div_lt_div_iff₀ (by positivity) hp0]
      have hmul := (lt_div_iff₀ (by positivity : 0 < (α + K) ^ 2)).mp hp
      nlinarith only [hmul]
    have hcomp : α * w ^ 2 - (α + K) * w + K / p =
        α * (w - (α + K) / (2 * α)) ^ 2 + (K / p - (α + K) ^ 2 / (4 * α)) := by
      field_simp [ne_of_gt hα]; ring
    rw [hcomp]
    have hsq : 0 ≤ α * (w - (α + K) / (2 * α)) ^ 2 := by positivity
    linarith only [hsq, hdisc]
  · have hpc : pCrit α K = 1 := by simp [pCrit, hKa]
    rw [hpc] at hp
    have hαK : α ≤ K := not_lt.mp hKa
    have h1p : 1 < 1 / p := (one_lt_div hp0).mpr hp
    by_cases hw1 : w ≤ 1
    · have heq : α * w ^ 2 - (α + K) * w + K / p =
          α * (1 - w) ^ 2 + (K - α) * (1 - w) + K * (1 / p - 1) := by ring
      rw [heq]
      have h1 : 0 ≤ α * (1 - w) ^ 2 := by positivity
      have h2 : 0 ≤ (K - α) * (1 - w) := mul_nonneg (by linarith only [hαK]) (by linarith only [hw1])
      have h3 : 0 < K * (1 / p - 1) := mul_pos hK (by linarith only [h1p])
      linarith only [h1, h2, h3]
    · push Not at hw1
      have heq : α * w ^ 2 - (α + K) * w + K / p =
          α * w * (w - 1) + K * (1 / p - w) := by ring
      rw [heq]
      have h1 : 0 < α * w * (w - 1) :=
        mul_pos (mul_pos hα (by linarith only [hw1])) (by linarith only [hw1])
      have h2 : 0 ≤ K * (1 / p - w) := mul_nonneg (le_of_lt hK) (by linarith only [hw])
      linarith only [h1, h2]

private noncomputable def t09_Q (α K p s : ℝ) : ℝ :=
  α * s ^ 2 / p - (α + K) * s + K

private lemma t09_Q_eq (α K p s : ℝ) (hp0 : 0 < p) :
    p * pruferQuad α K p (s / p) = t09_Q α K p s := by
  unfold pruferQuad t09_Q
  field_simp [ne_of_gt hp0]

private lemma t09_Q_pos (α K p s : ℝ) (hα : 0 < α) (hK : 0 < K)
    (hp0 : 0 < p) (hp : p < pCrit α K) (hs : s ≤ 1) :
    0 < t09_Q α K p s := by
  rw [← t09_Q_eq α K p s hp0]
  have hw : s / p ≤ 1 / p := div_le_div_of_nonneg_right hs (le_of_lt hp0)
  exact mul_pos hp0 (t09_pruferQuad_pos α K p (s / p) hα hK hp0 hp hw)

private lemma t09_transitPlus_eq_scaled (α K p : ℝ) (hp0 : 0 < p) :
    transitPlus α K p = ∫ s in (0 : ℝ)..1, 1 / (2 * t09_Q α K p s) := by
  unfold transitPlus
  have hne : p ≠ 0 := ne_of_gt hp0
  have hsub := intervalIntegral.integral_comp_div
    (f := fun w => 1 / (2 * pruferQuad α K p w)) (a := (0 : ℝ)) (b := 1) hne
  simp only [zero_div, smul_eq_mul] at hsub
  have hmul : (∫ w in (0 : ℝ)..(1 / p), 1 / (2 * pruferQuad α K p w)) =
      (1 / p) * ∫ s in (0 : ℝ)..1, 1 / (2 * pruferQuad α K p (s / p)) := by
    rw [hsub]; field_simp [hne]
  rw [hmul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [← t09_Q_eq α K p s hp0]
  ring

private lemma t09_arctan_integral_Iic (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    MeasureTheory.IntegrableOn (fun w : ℝ => 1 / (A * w ^ 2 + B)) (Set.Iic 0) ∧
    (∫ w in Set.Iic (0 : ℝ), 1 / (A * w ^ 2 + B)) = Real.pi / (2 * Real.sqrt (A * B)) := by
  have hpos : ∀ w : ℝ, 0 < A * w ^ 2 + B := fun w => by positivity
  set c : ℝ := Real.sqrt (A / B)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hA hB)
  have hc_sq : c ^ 2 = A / B := Real.sq_sqrt (le_of_lt (div_pos hA hB))
  let F : ℝ → ℝ := fun w => (1 / Real.sqrt (A * B)) * Real.arctan (c * w)
  have hderiv : ∀ w ∈ Set.Ici (0 : ℝ), HasDerivAt F (1 / (A * w ^ 2 + B)) w := by
    intro w _
    have hcw : HasDerivAt (fun x : ℝ => c * x) c w := by
      simpa using (hasDerivAt_id w).const_mul c
    have hatan := hcw.arctan.const_mul (1 / Real.sqrt (A * B))
    convert hatan using 1
    have hden : 1 + (c * w) ^ 2 = (A * w ^ 2 + B) / B := by
      rw [mul_pow, hc_sq]; field_simp [ne_of_gt hB]; ring
    have hc_prod : c / Real.sqrt (A * B) = 1 / B := by
      have hsq : Real.sqrt (A * B) = Real.sqrt A * Real.sqrt B := Real.sqrt_mul (le_of_lt hA) B
      have hdiv : c = Real.sqrt A / Real.sqrt B := Real.sqrt_div (le_of_lt hA) B
      rw [hdiv, hsq]
      have hA_ne : Real.sqrt A ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA)
      have hB_ne : Real.sqrt B ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hB)
      field_simp [hA_ne, hB_ne]
      exact (Real.sq_sqrt (le_of_lt hB)).symm
    rw [hden]
    have hAB_ne : Real.sqrt (A * B) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos hA hB))
    calc 1 / (A * w ^ 2 + B)
        = (1 / B) * (1 / ((A * w ^ 2 + B) / B)) := by
          field_simp [ne_of_gt hB, ne_of_gt (hpos w)]
      _ = (c / Real.sqrt (A * B)) * (1 / ((A * w ^ 2 + B) / B)) := by rw [hc_prod]
      _ = 1 / Real.sqrt (A * B) * (1 / ((A * w ^ 2 + B) / B) * c) := by ring
  have hnn : ∀ w ∈ Set.Ioi (0 : ℝ), 0 ≤ 1 / (A * w ^ 2 + B) := fun w _ => le_of_lt (div_pos one_pos (hpos w))
  have hinf : Filter.Tendsto F Filter.atTop (nhds (Real.pi / (2 * Real.sqrt (A * B)))) := by
    have hmul : Filter.Tendsto (fun w : ℝ => c * w) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.const_mul_atTop hc
    have hatan : Filter.Tendsto (fun w : ℝ => Real.arctan (c * w)) Filter.atTop (nhds (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hmul
    convert hatan.const_mul (1 / Real.sqrt (A * B)) using 1
    congr 1; ring
  have hint_Ioi : MeasureTheory.IntegrableOn (fun w : ℝ => 1 / (A * w ^ 2 + B)) (Set.Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hinf
  have hval_Ioi : (∫ w in Set.Ioi (0 : ℝ), 1 / (A * w ^ 2 + B)) =
      Real.pi / (2 * Real.sqrt (A * B)) := by
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hinf
    simp only [F, mul_zero, Real.arctan_zero, sub_zero] at h
    exact h
  have hint_Iic : MeasureTheory.IntegrableOn (fun w : ℝ => 1 / (A * w ^ 2 + B)) (Set.Iic 0) := by
    have hind_Ioi : MeasureTheory.Integrable
        ((Set.Ioi (0 : ℝ)).indicator (fun w : ℝ => 1 / (A * w ^ 2 + B))) :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr hint_Ioi
    have hind_neg := hind_Ioi.comp_neg
    have heq_ind : (fun w : ℝ => (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ => 1 / (A * x ^ 2 + B)) (-w)) =
        (Set.Iio (0 : ℝ)).indicator (fun w : ℝ => 1 / (A * w ^ 2 + B)) := by
      funext w
      by_cases hw : w < 0
      · have hposw : -w ∈ Set.Ioi (0 : ℝ) := by show 0 < -w; linarith only [hw]
        rw [Set.indicator_of_mem hposw, Set.indicator_of_mem (show w ∈ Set.Iio (0 : ℝ) from hw), neg_sq]
      · have hnot : -w ∉ Set.Ioi (0 : ℝ) := by show ¬(0 < -w); linarith only [hw]
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem (show w ∉ Set.Iio (0 : ℝ) from hw)]
    rw [heq_ind, MeasureTheory.integrable_indicator_iff measurableSet_Iio] at hind_neg
    have hIic_eq : Set.Iic (0 : ℝ) = Set.Iio (0 : ℝ) ∪ {0} := by
      ext x; simp [le_iff_lt_or_eq]
    rw [hIic_eq]
    exact hind_neg.union (MeasureTheory.integrableOn_singleton (hx := by simp))
  have hval_Iic : (∫ w in Set.Iic (0 : ℝ), 1 / (A * w ^ 2 + B)) =
      Real.pi / (2 * Real.sqrt (A * B)) := by
    have hcomp := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := fun w => 1 / (A * w ^ 2 + B))
    simp only [neg_zero, neg_sq] at hcomp
    rw [← hcomp, hval_Ioi]
  exact ⟨hint_Iic, hval_Iic⟩

private lemma t09_transitMinus_integrable_and_le (α K p : ℝ)
    (hα : 0 < α) (hK : 0 < K) (hp0 : 0 < p) :
    MeasureTheory.IntegrableOn (fun w : ℝ => 1 / (2 * pruferQuad α K p w)) (Set.Iic 0) ∧
    0 ≤ transitMinus α K p ∧
    transitMinus α K p ≤ (Real.pi / 4) * Real.sqrt (p / (α * K)) := by
  have hbase := t09_arctan_integral_Iic α (K / p) hα (div_pos hK hp0)
  have hdom : MeasureTheory.IntegrableOn (fun w : ℝ => (1 / 2 : ℝ) * (1 / (α * w ^ 2 + K / p)))
      (Set.Iic 0) := hbase.1.const_mul (1 / 2)
  have hpt_nn : ∀ w ∈ Set.Iic (0 : ℝ), 0 ≤ 1 / (2 * pruferQuad α K p w) := by
    intro w hw
    have hw0 : w ≤ 0 := hw
    have hD : 0 < pruferQuad α K p w := by
      unfold pruferQuad
      have h1 : 0 ≤ α * w ^ 2 := by positivity
      have h2 : 0 ≤ -(α + K) * w := by nlinarith only [hα, hK, hw0]
      have h3 : 0 < K / p := div_pos hK hp0
      linarith only [h1, h2, h3]
    positivity
  have hpt_le : ∀ w ∈ Set.Iic (0 : ℝ),
      1 / (2 * pruferQuad α K p w) ≤ (1 / 2 : ℝ) * (1 / (α * w ^ 2 + K / p)) := by
    intro w hw
    have hw0 : w ≤ 0 := hw
    have hlow : 0 < α * w ^ 2 + K / p := by positivity
    have hge : α * w ^ 2 + K / p ≤ pruferQuad α K p w := by
      unfold pruferQuad; nlinarith only [hα, hK, hw0]
    have h1 : 1 / pruferQuad α K p w ≤ 1 / (α * w ^ 2 + K / p) :=
      one_div_le_one_div_of_le hlow hge
    calc 1 / (2 * pruferQuad α K p w)
        = (1 / 2 : ℝ) * (1 / pruferQuad α K p w) := by ring
      _ ≤ (1 / 2 : ℝ) * (1 / (α * w ^ 2 + K / p)) := by linarith only [h1]
  have hcont : ContinuousOn (fun w : ℝ => 1 / (2 * pruferQuad α K p w)) (Set.Iic 0) := by
    refine continuousOn_const.div ?_ fun w hw => ?_
    · unfold pruferQuad; fun_prop
    · have hw0 : w ≤ 0 := hw
      have hD : 0 < pruferQuad α K p w := by
        unfold pruferQuad; nlinarith only [hα, hK, hw0, div_pos hK hp0, sq_nonneg w]
      linarith only [hD]
  have hint : MeasureTheory.IntegrableOn (fun w : ℝ => 1 / (2 * pruferQuad α K p w)) (Set.Iic 0) := by
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Iic) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iic] with w hw
    rw [Real.norm_of_nonneg (hpt_nn w hw)]
    exact hpt_le w hw
  have hnn : 0 ≤ transitMinus α K p :=
    MeasureTheory.setIntegral_nonneg measurableSet_Iic hpt_nn
  have hle : transitMinus α K p ≤ (Real.pi / 4) * Real.sqrt (p / (α * K)) := by
    have hmono : transitMinus α K p ≤
        ∫ w in Set.Iic (0 : ℝ), (1 / 2 : ℝ) * (1 / (α * w ^ 2 + K / p)) :=
      MeasureTheory.setIntegral_mono_on hint hdom measurableSet_Iic hpt_le
    rw [MeasureTheory.integral_const_mul, hbase.2] at hmono
    have hsqrt_eq : 1 / Real.sqrt (α * (K / p)) = Real.sqrt (p / (α * K)) := by
      rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
      congr 1; field_simp [ne_of_gt hα, ne_of_gt hK, ne_of_gt hp0]
    have hrhs : (1 / 2 : ℝ) * (Real.pi / (2 * Real.sqrt (α * (K / p)))) =
        (Real.pi / 4) * Real.sqrt (p / (α * K)) := by
      rw [← hsqrt_eq]; ring
    linarith only [hmono, hrhs]
  exact ⟨hint, hnn, hle⟩

private lemma t09_transitPlus_le_small_p (α K p : ℝ) (hα : 0 < α) (hK : 0 < K)
    (hp0 : 0 < p) (hp_small : p ≤ α * K / (α + K) ^ 2) :
    0 ≤ transitPlus α K p ∧ transitPlus α K p ≤ (Real.pi / 2) * Real.sqrt (p / (α * K)) := by
  have hp_lt : p < pCrit α K := by
    unfold pCrit
    split_ifs with h
    · have hpos : 0 < α * K / (α + K) ^ 2 := by positivity
      have h4 : 4 * α * K / (α + K) ^ 2 = 4 * (α * K / (α + K) ^ 2) := by ring
      linarith only [hp_small, hpos, h4]
    · have hle1 : α * K / (α + K) ^ 2 < 1 := by
        rw [div_lt_one (by positivity : 0 < (α + K) ^ 2)]
        nlinarith only [hα, hK, sq_nonneg (α - K)]
      linarith only [hp_small, hle1]
  rw [t09_transitPlus_eq_scaled α K p hp0]
  have hQ_lb : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      α * s ^ 2 / (2 * p) + K / 2 ≤ t09_Q α K p s := by
    intro s _
    unfold t09_Q
    have hdisc : 0 ≤ K / 2 - (α + K) ^ 2 * p / (2 * α) := by
      have hmul := (le_div_iff₀ (by positivity : 0 < (α + K) ^ 2)).mp hp_small
      have h1 : (α + K) ^ 2 * p / (2 * α) ≤ K / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hmul]
      linarith only [h1]
    have hcomp : α * s ^ 2 / p - (α + K) * s + K - (α * s ^ 2 / (2 * p) + K / 2) =
        (α / (2 * p)) * (s - (α + K) * p / α) ^ 2 + (K / 2 - (α + K) ^ 2 * p / (2 * α)) := by
      field_simp [ne_of_gt hα, ne_of_gt hp0]; ring
    have hsq : 0 ≤ (α / (2 * p)) * (s - (α + K) * p / α) ^ 2 := by positivity
    linarith only [hcomp, hsq, hdisc]
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, 1 / (2 * t09_Q α K p s) :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs =>
      le_of_lt (div_pos one_pos (mul_pos two_pos (t09_Q_pos α K p s hα hK hp0 hp_lt hs.2)))
  have hcontQ : ContinuousOn (fun s => 1 / (2 * t09_Q α K p s)) (Set.Icc 0 1) := by
    refine continuousOn_const.div ?_ fun s hs =>
      ne_of_gt (mul_pos two_pos (t09_Q_pos α K p s hα hK hp0 hp_lt hs.2))
    unfold t09_Q; fun_prop
  have hcont_ub : ContinuousOn (fun s => 1 / (α * s ^ 2 / p + K)) (Set.Icc 0 1) := by
    refine continuousOn_const.div (by fun_prop) fun s _ => ne_of_gt (by positivity)
  have hle_int : (∫ s in (0 : ℝ)..1, 1 / (2 * t09_Q α K p s)) ≤
      ∫ s in (0 : ℝ)..1, 1 / (α * s ^ 2 / p + K) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcontQ.intervalIntegrable_of_Icc zero_le_one)
      (hcont_ub.intervalIntegrable_of_Icc zero_le_one) fun s hs => ?_
    have hpos : 0 < α * s ^ 2 / p + K := by positivity
    have h2 : α * s ^ 2 / p + K ≤ 2 * t09_Q α K p s := by
      have := hQ_lb s hs
      have h2eq : 2 * (α * s ^ 2 / (2 * p) + K / 2) = α * s ^ 2 / p + K := by ring
      linarith only [this, h2eq]
    exact one_div_le_one_div_of_le hpos h2
  set c : ℝ := Real.sqrt (α / (p * K))
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = α / (p * K) := Real.sq_sqrt (by positivity)
  let G : ℝ → ℝ := fun s => Real.sqrt (p / (α * K)) * Real.arctan (c * s)
  have hG_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (1 / (α * s ^ 2 / p + K)) s := by
    intro s _
    have hcs : HasDerivAt (fun x : ℝ => c * x) c s := by
      simpa using (hasDerivAt_id s).const_mul c
    convert hcs.arctan.const_mul (Real.sqrt (p / (α * K))) using 1
    have hden : 1 + (c * s) ^ 2 = (α * s ^ 2 / p + K) / K := by
      rw [mul_pow, hc_sq]; field_simp [ne_of_gt hp0, ne_of_gt hK]; ring
    have hprod : Real.sqrt (p / (α * K)) * c = 1 / K := by
      rw [← Real.sqrt_mul (by positivity)]
      have heq : p / (α * K) * (α / (p * K)) = (1 / K) ^ 2 := by
        field_simp [ne_of_gt hα, ne_of_gt hK, ne_of_gt hp0]
      rw [heq, Real.sqrt_sq (by positivity)]
    rw [hden]
    calc 1 / (α * s ^ 2 / p + K)
        = (1 / K) * (1 / ((α * s ^ 2 / p + K) / K)) := by
          field_simp [ne_of_gt hK, ne_of_gt (by positivity : 0 < α * s ^ 2 / p + K)]
      _ = (Real.sqrt (p / (α * K)) * c) * (1 / ((α * s ^ 2 / p + K) / K)) := by rw [hprod]
      _ = Real.sqrt (p / (α * K)) * (1 / ((α * s ^ 2 / p + K) / K) * c) := by ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
    (hcont_ub.intervalIntegrable_of_Icc zero_le_one)
  simp only [G, mul_zero, Real.arctan_zero, sub_zero, mul_one] at hftc
  have hatan_le : Real.arctan c ≤ Real.pi / 2 := le_of_lt (Real.arctan_lt_pi_div_two c)
  have hbound : Real.sqrt (p / (α * K)) * Real.arctan c ≤ (Real.pi / 2) * Real.sqrt (p / (α * K)) := by
    have h := mul_le_mul_of_nonneg_left hatan_le (Real.sqrt_nonneg (p / (α * K)))
    linarith only [h]
  exact ⟨hnn, le_trans hle_int (hftc ▸ hbound)⟩

private lemma t09_transitPlus_mono (α K : ℝ) (hα : 0 < α) (hK : 0 < K) :
    MonotoneOn (transitPlus α K) (Set.Ioo 0 (pCrit α K)) := by
  intro p₁ hp₁ p₂ hp₂ hle
  rw [t09_transitPlus_eq_scaled α K p₁ hp₁.1, t09_transitPlus_eq_scaled α K p₂ hp₂.1]
  have hcont₁ : ContinuousOn (fun s => 1 / (2 * t09_Q α K p₁ s)) (Set.Icc 0 1) :=
    continuousOn_const.div (by unfold t09_Q; fun_prop) fun s hs =>
      ne_of_gt (mul_pos two_pos (t09_Q_pos α K p₁ s hα hK hp₁.1 hp₁.2 hs.2))
  have hcont₂ : ContinuousOn (fun s => 1 / (2 * t09_Q α K p₂ s)) (Set.Icc 0 1) :=
    continuousOn_const.div (by unfold t09_Q; fun_prop) fun s hs =>
      ne_of_gt (mul_pos two_pos (t09_Q_pos α K p₂ s hα hK hp₂.1 hp₂.2 hs.2))
  refine intervalIntegral.integral_mono_on zero_le_one
    (hcont₁.intervalIntegrable_of_Icc zero_le_one)
    (hcont₂.intervalIntegrable_of_Icc zero_le_one) fun s hs => ?_
  have hpos₂ : 0 < 2 * t09_Q α K p₂ s :=
    mul_pos two_pos (t09_Q_pos α K p₂ s hα hK hp₂.1 hp₂.2 hs.2)
  apply one_div_le_one_div_of_le hpos₂
  unfold t09_Q
  have hdiv : α * s ^ 2 / p₂ ≤ α * s ^ 2 / p₁ :=
    div_le_div_of_nonneg_left (by positivity) hp₁.1 hle
  linarith only [hdiv]

private lemma t09_transitMinus_mono (α K : ℝ) (hα : 0 < α) (hK : 0 < K) :
    MonotoneOn (transitMinus α K) (Set.Ioo 0 (pCrit α K)) := by
  intro p₁ hp₁ p₂ hp₂ hle
  have hint₁ := (t09_transitMinus_integrable_and_le α K p₁ hα hK hp₁.1).1
  have hint₂ := (t09_transitMinus_integrable_and_le α K p₂ hα hK hp₂.1).1
  refine MeasureTheory.setIntegral_mono_on hint₁ hint₂ measurableSet_Iic fun w hw => ?_
  have hw0 : w ≤ 0 := hw
  have hpos₂ : 0 < 2 * pruferQuad α K p₂ w := by
    unfold pruferQuad
    have hD : 0 < α * w ^ 2 - (α + K) * w + K / p₂ := by
      nlinarith only [hα, hK, hw0, div_pos hK hp₂.1, sq_nonneg w]
    linarith only [hD]
  apply one_div_le_one_div_of_le hpos₂
  unfold pruferQuad
  have hdiv : K / p₂ ≤ K / p₁ := div_le_div_of_nonneg_left (le_of_lt hK) hp₁.1 hle
  linarith only [hdiv]

private lemma t09_transitPlus_cont (α K : ℝ) (hα : 0 < α) (hK : 0 < K) :
    ContinuousOn (transitPlus α K) (Set.Ioo 0 (pCrit α K)) := by
  intro p₀ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set a : ℝ := p₀ / 2
  set b : ℝ := (p₀ + pCrit α K) / 2
  have ha0 : 0 < a := by dsimp only [a]; linarith only [hp₀.1]
  have hab : a < p₀ := by dsimp only [a]; linarith only [hp₀.1]
  have hb_gt : p₀ < b := by dsimp only [b]; linarith only [hp₀.2]
  have hb_lt : b < pCrit α K := by dsimp only [b]; linarith only [hp₀.2]
  have hb0 : 0 < b := lt_trans hp₀.1 hb_gt
  have hQ_cont : ContinuousOn (fun s => t09_Q α K b s) (Set.Icc 0 1) := by
    unfold t09_Q; fun_prop
  obtain ⟨s_min, hs_min, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ hQ_cont
  set c : ℝ := t09_Q α K b s_min
  have hc : 0 < c := t09_Q_pos α K b s_min hα hK hb0 hb_lt hs_min.2
  set L : ℝ := α / (2 * c ^ 2 * a ^ 2)
  have hL : 0 < L := by positivity
  refine ⟨min (min (p₀ - a) (b - p₀)) (ε / (L + 1)), ?_, ?_⟩
  · exact lt_min (lt_min (by linarith only [hab]) (by linarith only [hb_gt]))
      (div_pos hε (by positivity))
  · intro p hp hdist
    rw [Real.dist_eq] at hdist ⊢
    have hpa : a < p := by
      have := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _))
      linarith only [(abs_lt.mp this).1]
    have hpb : p < b := by
      have := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
      linarith only [(abs_lt.mp this).2]
    have hpe : |p - p₀| < ε / (L + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
    rw [t09_transitPlus_eq_scaled α K p hp.1, t09_transitPlus_eq_scaled α K p₀ hp₀.1]
    have hcontp : ContinuousOn (fun s => 1 / (2 * t09_Q α K p s)) (Set.Icc 0 1) :=
      continuousOn_const.div (by unfold t09_Q; fun_prop) fun s hs =>
        ne_of_gt (mul_pos two_pos (t09_Q_pos α K p s hα hK hp.1 hp.2 hs.2))
    have hcontp₀ : ContinuousOn (fun s => 1 / (2 * t09_Q α K p₀ s)) (Set.Icc 0 1) :=
      continuousOn_const.div (by unfold t09_Q; fun_prop) fun s hs =>
        ne_of_gt (mul_pos two_pos (t09_Q_pos α K p₀ s hα hK hp₀.1 hp₀.2 hs.2))
    rw [← intervalIntegral.integral_sub (hcontp.intervalIntegrable_of_Icc zero_le_one)
      (hcontp₀.intervalIntegrable_of_Icc zero_le_one)]
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖1 / (2 * t09_Q α K p s) - 1 / (2 * t09_Q α K p₀ s)‖ ≤ L * |p - p₀| := by
      intro s hs
      rw [Real.norm_eq_abs]
      have hQp : c ≤ t09_Q α K p s := by
        have h1 : c ≤ t09_Q α K b s := hmin hs
        have h2 : t09_Q α K b s ≤ t09_Q α K p s := by
          unfold t09_Q
          have := div_le_div_of_nonneg_left (by positivity : 0 ≤ α * s ^ 2) hp.1 (le_of_lt hpb)
          linarith only [this]
        linarith only [h1, h2]
      have hQp₀ : c ≤ t09_Q α K p₀ s := by
        have h1 : c ≤ t09_Q α K b s := hmin hs
        have h2 : t09_Q α K b s ≤ t09_Q α K p₀ s := by
          unfold t09_Q
          have := div_le_div_of_nonneg_left (by positivity : 0 ≤ α * s ^ 2) hp₀.1 (le_of_lt hb_gt)
          linarith only [this]
        linarith only [h1, h2]
      have hQp_pos : 0 < t09_Q α K p s := lt_of_lt_of_le hc hQp
      have hQp₀_pos : 0 < t09_Q α K p₀ s := lt_of_lt_of_le hc hQp₀
      have hdiff : 1 / (2 * t09_Q α K p s) - 1 / (2 * t09_Q α K p₀ s) =
          (α * s ^ 2 * (p - p₀)) / (2 * t09_Q α K p s * t09_Q α K p₀ s * p * p₀) := by
        have hQdiff : t09_Q α K p₀ s - t09_Q α K p s = α * s ^ 2 * (p - p₀) / (p * p₀) := by
          unfold t09_Q; field_simp [ne_of_gt hp.1, ne_of_gt hp₀.1]; ring
        field_simp [ne_of_gt hQp_pos, ne_of_gt hQp₀_pos, ne_of_gt hp.1, ne_of_gt hp₀.1]
        have hmul : (t09_Q α K p₀ s - t09_Q α K p s) * (p * p₀) = α * s ^ 2 * (p - p₀) := by
          rw [hQdiff]; field_simp [ne_of_gt hp.1, ne_of_gt hp₀.1]
        linear_combination hmul
      have hp_pos : 0 < p := hp.1
      have hp₀_pos : 0 < p₀ := hp₀.1
      rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_pos hα, abs_of_nonneg (sq_nonneg s),
        abs_of_pos (by positivity : 0 < 2 * t09_Q α K p s * t09_Q α K p₀ s * p * p₀)]
      have hs2 : s ^ 2 ≤ 1 := by nlinarith only [hs.1, hs.2]
      have hnum : α * s ^ 2 * |p - p₀| ≤ α * |p - p₀| := by
        calc α * s ^ 2 * |p - p₀|
            = α * |p - p₀| * s ^ 2 := by ring
          _ ≤ α * |p - p₀| * 1 := mul_le_mul_of_nonneg_left hs2 (by positivity)
          _ = α * |p - p₀| := mul_one _
      have hden_le : 2 * c ^ 2 * a ^ 2 ≤ 2 * t09_Q α K p s * t09_Q α K p₀ s * p * p₀ := by
        have h1 : c ^ 2 ≤ t09_Q α K p s * t09_Q α K p₀ s := by
          nlinarith only [hc, hQp, hQp₀]
        have h2 : a ^ 2 ≤ p * p₀ := by nlinarith only [ha0, hpa, hab]
        nlinarith only [h1, h2, sq_nonneg c, sq_nonneg a]
      calc α * s ^ 2 * |p - p₀| / (2 * t09_Q α K p s * t09_Q α K p₀ s * p * p₀)
          ≤ α * |p - p₀| / (2 * t09_Q α K p s * t09_Q α K p₀ s * p * p₀) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ α * |p - p₀| / (2 * c ^ 2 * a ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
        _ = L * |p - p₀| := by dsimp only [L]; ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := L * |p - p₀|) fun s hs => by
        rw [Set.uIoc_of_le zero_le_one] at hs
        exact hpt s ⟨le_of_lt hs.1, hs.2⟩
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hnorm
    have hlt : L * |p - p₀| < ε := by
      have h1 := mul_lt_mul_of_pos_left hpe hL
      have h2 : L * (ε / (L + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < L + 1)]
        nlinarith only [hε, hL]
      linarith only [h1, h2]
    exact lt_of_le_of_lt hnorm hlt

private lemma t09_transitMinus_cont (α K : ℝ) (hα : 0 < α) (hK : 0 < K) :
    ContinuousOn (transitMinus α K) (Set.Ioo 0 (pCrit α K)) := by
  intro p₀ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set a : ℝ := p₀ / 2
  set b : ℝ := (p₀ + pCrit α K) / 2
  have ha0 : 0 < a := by dsimp only [a]; linarith only [hp₀.1]
  have hab : a < p₀ := by dsimp only [a]; linarith only [hp₀.1]
  have hb_gt : p₀ < b := by dsimp only [b]; linarith only [hp₀.2]
  have hb0 : 0 < b := lt_trans hp₀.1 hb_gt
  have hbase := t09_arctan_integral_Iic α (K / b) hα (div_pos hK hb0)
  set I0 : ℝ := Real.pi / (2 * Real.sqrt (α * (K / b)))
  have hI0 : 0 < I0 := by positivity
  set L : ℝ := (b / (2 * a ^ 2)) * I0
  have hL : 0 < L := by positivity
  refine ⟨min (min (p₀ - a) (b - p₀)) (ε / (L + 1)), ?_, ?_⟩
  · exact lt_min (lt_min (by linarith only [hab]) (by linarith only [hb_gt]))
      (div_pos hε (by positivity))
  · intro p hp hdist
    rw [Real.dist_eq] at hdist ⊢
    have hpa : a < p := by
      have := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _))
      linarith only [(abs_lt.mp this).1]
    have hpb : p < b := by
      have := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
      linarith only [(abs_lt.mp this).2]
    have hpe : |p - p₀| < ε / (L + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
    have hintp := (t09_transitMinus_integrable_and_le α K p hα hK hp.1).1
    have hintp₀ := (t09_transitMinus_integrable_and_le α K p₀ hα hK hp₀.1).1
    unfold transitMinus
    rw [← MeasureTheory.integral_sub hintp hintp₀]
    have hpt : ∀ w ∈ Set.Iic (0 : ℝ),
        ‖1 / (2 * pruferQuad α K p w) - 1 / (2 * pruferQuad α K p₀ w)‖ ≤
          (b / (2 * a ^ 2) * |p - p₀|) * (1 / (α * w ^ 2 + K / b)) := by
      intro w hw
      have hw0 : w ≤ 0 := hw
      rw [Real.norm_eq_abs]
      have hDp_ge : α * w ^ 2 + K / b ≤ pruferQuad α K p w := by
        unfold pruferQuad
        have hdiv : K / b ≤ K / p := div_le_div_of_nonneg_left (le_of_lt hK) hp.1 (le_of_lt hpb)
        nlinarith only [hα, hK, hw0, hdiv]
      have hDp₀_ge : α * w ^ 2 + K / b ≤ pruferQuad α K p₀ w := by
        unfold pruferQuad
        have hdiv : K / b ≤ K / p₀ := div_le_div_of_nonneg_left (le_of_lt hK) hp₀.1 (le_of_lt hb_gt)
        nlinarith only [hα, hK, hw0, hdiv]
      have hbase_pos : 0 < α * w ^ 2 + K / b := by positivity
      have hKb_le : K / b ≤ pruferQuad α K p₀ w := by
        have : 0 ≤ α * w ^ 2 := by positivity
        linarith only [this, hDp₀_ge]
      have hDp_pos : 0 < pruferQuad α K p w := lt_of_lt_of_le hbase_pos hDp_ge
      have hDp₀_pos : 0 < pruferQuad α K p₀ w := lt_of_lt_of_le hbase_pos hDp₀_ge
      have hdiff : 1 / (2 * pruferQuad α K p w) - 1 / (2 * pruferQuad α K p₀ w) =
          (K * (p - p₀)) / (2 * pruferQuad α K p w * pruferQuad α K p₀ w * p * p₀) := by
        have hDdiff : pruferQuad α K p₀ w - pruferQuad α K p w = K * (p - p₀) / (p * p₀) := by
          unfold pruferQuad; field_simp [ne_of_gt hp.1, ne_of_gt hp₀.1]; ring
        field_simp [ne_of_gt hDp_pos, ne_of_gt hDp₀_pos, ne_of_gt hp.1, ne_of_gt hp₀.1]
        have hmul : (pruferQuad α K p₀ w - pruferQuad α K p w) * (p * p₀) = K * (p - p₀) := by
          rw [hDdiff]; field_simp [ne_of_gt hp.1, ne_of_gt hp₀.1]
        linear_combination hmul
      have hp_pos : 0 < p := hp.1
      have hp₀_pos : 0 < p₀ := hp₀.1
      rw [hdiff, abs_div, abs_mul, abs_of_pos hK,
        abs_of_pos (by positivity : 0 < 2 * pruferQuad α K p w * pruferQuad α K p₀ w * p * p₀)]
      have hden : 2 * (α * w ^ 2 + K / b) * (K / b) * a ^ 2 ≤
          2 * pruferQuad α K p w * pruferQuad α K p₀ w * p * p₀ := by
        have h1 : (α * w ^ 2 + K / b) * (K / b) ≤ pruferQuad α K p w * pruferQuad α K p₀ w :=
          mul_le_mul hDp_ge hKb_le (by positivity) (le_of_lt hDp_pos)
        have h2 : a ^ 2 ≤ p * p₀ := by nlinarith only [ha0, hpa, hab]
        have h3 : 0 < (α * w ^ 2 + K / b) * (K / b) := by positivity
        nlinarith only [h1, h2, h3, sq_nonneg a]
      calc K * |p - p₀| / (2 * pruferQuad α K p w * pruferQuad α K p₀ w * p * p₀)
          ≤ K * |p - p₀| / (2 * (α * w ^ 2 + K / b) * (K / b) * a ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (b / (2 * a ^ 2) * |p - p₀|) * (1 / (α * w ^ 2 + K / b)) := by
            field_simp [ne_of_gt hK, ne_of_gt hb0, ne_of_gt ha0, ne_of_gt hbase_pos]
    have hnorm_le : ‖∫ w in Set.Iic (0 : ℝ),
        (1 / (2 * pruferQuad α K p w) - 1 / (2 * pruferQuad α K p₀ w))‖ ≤ L * |p - p₀| := by
      have h1 := MeasureTheory.norm_integral_le_integral_norm
        (f := fun w => 1 / (2 * pruferQuad α K p w) - 1 / (2 * pruferQuad α K p₀ w))
        (μ := MeasureTheory.volume.restrict (Set.Iic 0))
      have h2 := MeasureTheory.setIntegral_mono_on (hintp.sub hintp₀).norm
        (hbase.1.const_mul (b / (2 * a ^ 2) * |p - p₀|)) measurableSet_Iic hpt
      rw [MeasureTheory.integral_const_mul, hbase.2] at h2
      have heq : b / (2 * a ^ 2) * |p - p₀| * I0 = L * |p - p₀| := by dsimp only [L]; ring
      exact le_trans h1 (heq ▸ h2)
    rw [Real.norm_eq_abs] at hnorm_le
    have hlt : L * |p - p₀| < ε := by
      have h1 := mul_lt_mul_of_pos_left hpe hL
      have h2 : L * (ε / (L + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < L + 1)]
        nlinarith only [hε, hL]
      linarith only [h1, h2]
    exact lt_of_le_of_lt hnorm_le hlt

private lemma t09_transitPlus_blowup_weak (α K : ℝ) (hK : 0 < K) (hKa : K < α) :
    Filter.Tendsto (transitPlus α K)
      (nhdsWithin (pCrit α K) (Set.Iio (pCrit α K))) Filter.atTop := by
  have hα : 0 < α := lt_trans hK hKa
  have hpc_eq : pCrit α K = 4 * α * K / (α + K) ^ 2 := by simp [pCrit, hKa]
  have hpc_pos : 0 < pCrit α K := by rw [hpc_eq]; positivity
  set w₀ : ℝ := (α + K) / (2 * α)
  have hw₀_pos : 0 < w₀ := by positivity
  have hw₀_lt : w₀ < 1 / pCrit α K := by
    rw [hpc_eq, one_div_div]
    dsimp only [w₀]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hprod : 0 < (α + K) * (2 * α) * (α - K) :=
      mul_pos (mul_pos (by linarith only [hα, hK]) (by linarith only [hα])) (by linarith only [hKa])
    nlinarith only [hprod]
  set r₀ : ℝ := min w₀ (1 / pCrit α K - w₀)
  have hr₀_pos : 0 < r₀ := lt_min hw₀_pos (by linarith only [hw₀_lt])
  rw [Filter.tendsto_atTop]
  intro M
  set Mpos : ℝ := max M 1
  have hMpos : 0 < Mpos := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set δ₀ : ℝ := min (α * r₀ ^ 2 / 2) (1 / (4 * α * Mpos ^ 2))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hδ_tend : Filter.Tendsto (fun p : ℝ => K / p - (α + K) ^ 2 / (4 * α))
      (nhdsWithin (pCrit α K) (Set.Iio (pCrit α K))) (nhds 0) := by
    have hcont : ContinuousAt (fun p : ℝ => K / p - (α + K) ^ 2 / (4 * α)) (pCrit α K) :=
      (continuousAt_const.div continuousAt_id (ne_of_gt hpc_pos)).sub continuousAt_const
    have hval : K / pCrit α K - (α + K) ^ 2 / (4 * α) = 0 := by
      rw [hpc_eq]; field_simp [ne_of_gt hα, ne_of_gt hK]; ring
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev_pos : ∀ᶠ p in nhdsWithin (pCrit α K) (Set.Iio (pCrit α K)), 0 < p :=
    nhdsWithin_le_nhds (Ioi_mem_nhds hpc_pos)
  have hev_lt : ∀ᶠ p in nhdsWithin (pCrit α K) (Set.Iio (pCrit α K)), p < pCrit α K :=
    self_mem_nhdsWithin
  have hev_δ : ∀ᶠ p in nhdsWithin (pCrit α K) (Set.Iio (pCrit α K)),
      K / p - (α + K) ^ 2 / (4 * α) < δ₀ :=
    hδ_tend.eventually (gt_mem_nhds hδ₀_pos)
  filter_upwards [hev_pos, hev_lt, hev_δ] with p hp0 hplt hδlt
  set δ : ℝ := K / p - (α + K) ^ 2 / (4 * α)
  have hδ_pos : 0 < δ := by
    have hpc_val : K / pCrit α K = (α + K) ^ 2 / (4 * α) := by
      rw [hpc_eq]; field_simp [ne_of_gt hα, ne_of_gt hK]
    have hdiv : K / pCrit α K < K / p := div_lt_div_of_pos_left hK hp0 hplt
    dsimp only [δ]; linarith only [hpc_val, hdiv]
  set h : ℝ := Real.sqrt (δ / α)
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (div_pos hδ_pos hα)
  have hh_lt : h < r₀ := by
    have h1 : δ < α * r₀ ^ 2 := lt_of_lt_of_le hδlt
      (le_trans (min_le_left _ _) (by linarith only [show 0 < α * r₀ ^ 2 by positivity]))
    have h2 : δ / α < r₀ ^ 2 := (div_lt_iff₀ hα).mpr (by linarith only [h1])
    calc h = Real.sqrt (δ / α) := rfl
      _ < Real.sqrt (r₀ ^ 2) := Real.sqrt_lt_sqrt (by positivity) h2
      _ = r₀ := Real.sqrt_sq (le_of_lt hr₀_pos)
  have ha_ge0 : 0 ≤ w₀ - h := by
    have : r₀ ≤ w₀ := min_le_left _ _
    linarith only [hh_lt, this]
  have hb_le : w₀ + h ≤ 1 / p := by
    have h1 : r₀ ≤ 1 / pCrit α K - w₀ := min_le_right _ _
    have h2 : 1 / pCrit α K < 1 / p := one_div_lt_one_div_of_lt hp0 hplt
    linarith only [hh_lt, h1, h2]
  have hcont : ContinuousOn (fun w => 1 / (2 * pruferQuad α K p w)) (Set.Icc 0 (1 / p)) :=
    continuousOn_const.div (by unfold pruferQuad; fun_prop) fun w hw =>
      ne_of_gt (mul_pos two_pos (t09_pruferQuad_pos α K p w hα hK hp0 hplt hw.2))
  have hint0a : IntervalIntegrable (fun w => 1 / (2 * pruferQuad α K p w)) MeasureTheory.volume 0 (w₀ - h) :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl (by linarith only [hh_pos, hb_le]))).intervalIntegrable_of_Icc ha_ge0
  have hintab : IntervalIntegrable (fun w => 1 / (2 * pruferQuad α K p w)) MeasureTheory.volume (w₀ - h) (w₀ + h) :=
    (hcont.mono (Set.Icc_subset_Icc ha_ge0 hb_le)).intervalIntegrable_of_Icc (by linarith only [hh_pos])
  have hintb1 : IntervalIntegrable (fun w => 1 / (2 * pruferQuad α K p w)) MeasureTheory.volume (w₀ + h) (1 / p) :=
    (hcont.mono (Set.Icc_subset_Icc (by linarith only [ha_ge0, hh_pos]) le_rfl)).intervalIntegrable_of_Icc hb_le
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint0a hintab
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint0a.trans hintab) hintb1
  have hnn1 : 0 ≤ ∫ w in (0 : ℝ)..(w₀ - h), 1 / (2 * pruferQuad α K p w) :=
    intervalIntegral.integral_nonneg ha_ge0 fun w hw =>
      le_of_lt (div_pos one_pos (mul_pos two_pos (t09_pruferQuad_pos α K p w hα hK hp0 hplt (by linarith only [hw.2, hh_pos, hb_le]))))
  have hnn2 : 0 ≤ ∫ w in (w₀ + h)..(1 / p), 1 / (2 * pruferQuad α K p w) :=
    intervalIntegral.integral_nonneg hb_le fun w hw =>
      le_of_lt (div_pos one_pos (mul_pos two_pos (t09_pruferQuad_pos α K p w hα hK hp0 hplt hw.2)))
  have hmid : 2 * h * (1 / (4 * δ)) ≤ ∫ w in (w₀ - h)..(w₀ + h), 1 / (2 * pruferQuad α K p w) := by
    have hconst : ∫ w in (w₀ - h)..(w₀ + h), (1 / (4 * δ)) = 2 * h * (1 / (4 * δ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith only [hh_pos])
      intervalIntegrable_const hintab fun w hw => ?_
    have hcomp : pruferQuad α K p w = α * (w - w₀) ^ 2 + δ := by
      unfold pruferQuad; dsimp only [w₀, δ]; field_simp [ne_of_gt hα]; ring
    have hw_sq : (w - w₀) ^ 2 ≤ h ^ 2 := by
      have h1 : -h ≤ w - w₀ := by linarith only [hw.1]
      have h2 : w - w₀ ≤ h := by linarith only [hw.2]
      nlinarith only [h1, h2]
    have hh_sq : h ^ 2 = δ / α := Real.sq_sqrt (by positivity)
    have hD_le : pruferQuad α K p w ≤ 2 * δ := by
      rw [hcomp]
      have : α * (w - w₀) ^ 2 ≤ α * (δ / α) := by
        rw [← hh_sq]; exact mul_le_mul_of_nonneg_left hw_sq (le_of_lt hα)
      have hcancel : α * (δ / α) = δ := mul_div_cancel₀ δ (ne_of_gt hα)
      linarith only [this, hcancel]
    have hD_pos : 0 < 2 * pruferQuad α K p w :=
      mul_pos two_pos (t09_pruferQuad_pos α K p w hα hK hp0 hplt (le_trans hw.2 hb_le))
    exact one_div_le_one_div_of_le hD_pos (by linarith only [hD_le])
  have hge_M : M ≤ 2 * h * (1 / (4 * δ)) := by
    have hδ_le : δ ≤ 1 / (4 * α * Mpos ^ 2) := le_of_lt (lt_of_lt_of_le hδlt (min_le_right _ _))
    have hsq_ge : Mpos ^ 2 ≤ 1 / (4 * α * δ) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 := (le_div_iff₀ (by positivity : 0 < 4 * α * Mpos ^ 2)).mp hδ_le
      linarith only [h1]
    have hval_sq : (2 * h * (1 / (4 * δ))) ^ 2 = 1 / (4 * α * δ) := by
      have hh_sq : h ^ 2 = δ / α := Real.sq_sqrt (by positivity)
      calc (2 * h * (1 / (4 * δ))) ^ 2 = h ^ 2 / (4 * δ ^ 2) := by field_simp; ring
        _ = (δ / α) / (4 * δ ^ 2) := by rw [hh_sq]
        _ = 1 / (4 * α * δ) := by field_simp [ne_of_gt hα, ne_of_gt hδ_pos]
    have hle_Mpos : Mpos ≤ 2 * h * (1 / (4 * δ)) := by
      nlinarith only [hMpos, hh_pos, hδ_pos, hsq_ge, hval_sq,
        show 0 ≤ 2 * h * (1 / (4 * δ)) by positivity]
    exact le_trans (le_max_left M 1) hle_Mpos
  unfold transitPlus
  linarith only [hsplit1, hsplit2, hnn1, hnn2, hmid, hge_M]

private lemma t09_transitPlus_pos (α K p : ℝ) (hα : 0 < α) (hK : 0 < K)
    (hp0 : 0 < p) (hp : p < pCrit α K) :
    0 < transitPlus α K p := by
  rw [t09_transitPlus_eq_scaled α K p hp0]
  have hQ_cont : ContinuousOn (fun s => t09_Q α K p s) (Set.Icc 0 1) := by
    unfold t09_Q; fun_prop
  obtain ⟨s_max, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ hQ_cont
  set U : ℝ := t09_Q α K p s_max
  have hU_pos : 0 < U := lt_of_lt_of_le (t09_Q_pos α K p 0 hα hK hp0 hp zero_le_one)
    (hmax (Set.left_mem_Icc.mpr zero_le_one))
  have hcont : ContinuousOn (fun s => 1 / (2 * t09_Q α K p s)) (Set.Icc 0 1) :=
    continuousOn_const.div (by unfold t09_Q; fun_prop) fun s hs =>
      ne_of_gt (mul_pos two_pos (t09_Q_pos α K p s hα hK hp0 hp hs.2))
  have hconst : (1 / (2 * U)) = ∫ _ in (0 : ℝ)..1, (1 / (2 * U)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hle : (∫ _ in (0 : ℝ)..1, (1 / (2 * U))) ≤ ∫ s in (0 : ℝ)..1, 1 / (2 * t09_Q α K p s) :=
    intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hcont.intervalIntegrable_of_Icc zero_le_one) fun s hs =>
      one_div_le_one_div_of_le (mul_pos two_pos (t09_Q_pos α K p s hα hK hp0 hp hs.2))
        (by have hm : t09_Q α K p s ≤ U := hmax hs; linarith only [hm])
  have hpos : 0 < 1 / (2 * U) := by positivity
  linarith only [hconst, hle, hpos]

theorem t09_bang_bang_optimal_control_and_root_uniqueness :
    (∀ (α K κ θ lam : ℝ), 0 < α → 0 < K → 0 ≤ κ → κ ≤ K →
      2 * α * Real.sin θ ^ 2 - 2 * (α + κ) * Real.sin θ * Real.cos θ +
          2 * κ * lam * Real.cos θ ^ 2 ≤
        2 * α * Real.sin θ ^ 2 - 2 * α * Real.sin θ * Real.cos θ +
          2 * K * max 0 (Real.cos θ * (lam * Real.cos θ - Real.sin θ))) ∧
    (∀ (α p : ℝ), 0 < α → 0 < p → p < 1 →
      (∫ w in Set.Ioi (1 / p), 1 / (2 * α * w * (w - 1))) = transitZero α p) ∧
    (∀ (α K T : ℝ) (n : ℕ), 0 < α → 0 < K → 0 < T → 1 ≤ n →
      StrictMonoOn (bangBangTime α K n) (Set.Ioo 0 (pCrit α K)) ∧
      ContinuousOn (bangBangTime α K n) (Set.Ioo 0 (pCrit α K)) ∧
      Filter.Tendsto (bangBangTime α K n) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (bangBangTime α K n)
        (nhdsWithin (pCrit α K) (Set.Iio (pCrit α K))) Filter.atTop ∧
      (∃! p : ℝ, p ∈ Set.Ioo 0 (pCrit α K) ∧ bangBangTime α K n p = T) ∧
      (∀ p : ℝ, p ∈ Set.Ioo 0 (pCrit α K) → bangBangTime α K n p = T →
        p < 1 - Real.exp (-(2 * α * T / (n : ℝ))))) ∧
    (∀ (α T p : ℝ) (n : ℕ), 0 < α → 0 < T → 1 ≤ n →
      0 < p → p < 1 - Real.exp (-(2 * α * T / (n : ℝ))) →
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K → bangBangTime α K n p < T) := by
  refine ⟨t09_pointwise_bang_bang, t09_off_leg_integral, ?_, ?_⟩
  · -- Part 3: StrictMonoOn, ContinuousOn, boundary limits, unique root, strict ceiling bound
    intro α K T n hα hK hT hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [this]
    have hpc := t09_pCrit_pos_le_one α K hα hK
    have hmono : StrictMonoOn (bangBangTime α K n) (Set.Ioo 0 (pCrit α K)) := by
      intro p₁ hp₁ p₂ hp₂ hlt
      have ht0 : transitZero α p₁ < transitZero α p₂ := by
        unfold transitZero
        have h1 : 1 - p₂ < 1 - p₁ := by linarith only [hlt]
        have h2 : 0 < 1 - p₂ := by linarith only [hp₂.2, hpc.2]
        have hlog := Real.log_lt_log h2 h1
        exact div_lt_div_of_pos_right (by linarith only [hlog]) (by positivity)
      have htp := t09_transitPlus_mono α K hα hK hp₁ hp₂ (le_of_lt hlt)
      have htm := t09_transitMinus_mono α K hα hK hp₁ hp₂ (le_of_lt hlt)
      unfold bangBangTime
      have hA : (n : ℝ) * (transitPlus α K p₁ + transitZero α p₁) <
          (n : ℝ) * (transitPlus α K p₂ + transitZero α p₂) :=
        mul_lt_mul_of_pos_left (by linarith only [htp, ht0]) hn_pos
      have hB : ((n : ℝ) - 1) * transitMinus α K p₁ ≤ ((n : ℝ) - 1) * transitMinus α K p₂ :=
        mul_le_mul_of_nonneg_left htm hn1_nn
      linarith only [hA, hB]
    have hcont : ContinuousOn (bangBangTime α K n) (Set.Ioo 0 (pCrit α K)) := by
      unfold bangBangTime
      have hc0 : ContinuousOn (transitZero α) (Set.Ioo 0 (pCrit α K)) := by
        unfold transitZero
        refine (ContinuousOn.neg ?_).div_const (2 * α)
        refine ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun p hp => ?_
        have : 0 < 1 - p := by linarith only [hp.2, hpc.2]
        exact ne_of_gt this
      exact (continuousOn_const.mul ((t09_transitPlus_cont α K hα hK).add hc0)).add
        (continuousOn_const.mul (t09_transitMinus_cont α K hα hK))
    have htend0 : Filter.Tendsto (bangBangTime α K n) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have ht0 : Filter.Tendsto (transitZero α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : ContinuousAt (transitZero α) 0 := by
          unfold transitZero
          have h1 : ContinuousAt (fun p : ℝ => Real.log (1 - p)) 0 :=
            (Real.continuousAt_log (by norm_num : (1 - (0 : ℝ)) ≠ 0)).comp
              (continuousAt_const.sub continuousAt_id)
          exact h1.neg.div_const (2 * α)
        simpa [transitZero] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hsqrt_tend : Filter.Tendsto (fun p : ℝ => Real.sqrt (p / (α * K)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : ContinuousAt (fun p : ℝ => Real.sqrt (p / (α * K))) 0 :=
          Real.continuous_sqrt.continuousAt.comp (continuousAt_id.div_const (α * K))
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have htp : Filter.Tendsto (transitPlus α K) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using hsqrt_tend.const_mul (Real.pi / 2)) ?_ ?_
        · filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < α * K / (α + K) ^ 2)] with p hp
          exact (t09_transitPlus_le_small_p α K p hα hK hp.1 (le_of_lt hp.2)).1
        · filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < α * K / (α + K) ^ 2)] with p hp
          exact (t09_transitPlus_le_small_p α K p hα hK hp.1 (le_of_lt hp.2)).2
      have htm : Filter.Tendsto (transitMinus α K) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using hsqrt_tend.const_mul (Real.pi / 4)) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with p hp
          exact (t09_transitMinus_integrable_and_le α K p hα hK hp).2.1
        · filter_upwards [self_mem_nhdsWithin] with p hp
          exact (t09_transitMinus_integrable_and_le α K p hα hK hp).2.2
      unfold bangBangTime
      simpa using ((htp.add ht0).const_mul (n : ℝ)).add (htm.const_mul ((n : ℝ) - 1))
    have htend_top : Filter.Tendsto (bangBangTime α K n)
        (nhdsWithin (pCrit α K) (Set.Iio (pCrit α K))) Filter.atTop := by
      have hev_pos : ∀ᶠ p in nhdsWithin (pCrit α K) (Set.Iio (pCrit α K)), 0 < p :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hpc.1)
      have hev_lt : ∀ᶠ p in nhdsWithin (pCrit α K) (Set.Iio (pCrit α K)), p < pCrit α K :=
        self_mem_nhdsWithin
      by_cases hKa : K < α
      · refine Filter.tendsto_atTop_mono' _ ?_ (t09_transitPlus_blowup_weak α K hK hKa)
        filter_upwards [hev_pos, hev_lt] with p hp0 hplt
        have htp_pos := t09_transitPlus_pos α K p hα hK hp0 hplt
        have ht0_nn : 0 ≤ transitZero α p := by
          unfold transitZero
          have h1 : 1 - p ≤ 1 := by linarith only [hp0]
          have hlog : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith only [hplt, hpc.2]) h1
          exact div_nonneg (by linarith only [hlog]) (by positivity)
        have htm_nn := (t09_transitMinus_integrable_and_le α K p hα hK hp0).2.1
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        unfold bangBangTime
        nlinarith only [hn1, hn1_nn, htp_pos, ht0_nn, htm_nn]
      · have hpc1 : pCrit α K = 1 := by simp [pCrit, hKa]
        have ht0_top : Filter.Tendsto (transitZero α)
            (nhdsWithin (pCrit α K) (Set.Iio (pCrit α K))) Filter.atTop := by
          rw [hpc1]
          have h1mp : Filter.Tendsto (fun p : ℝ => 1 - p) (nhdsWithin 1 (Set.Iio 1))
              (nhdsWithin 0 (Set.Ioi 0)) := by
            rw [tendsto_nhdsWithin_iff]
            have hc1 : ContinuousAt (fun p : ℝ => 1 - p) 1 := continuousAt_const.sub continuousAt_id
            refine ⟨by simpa using hc1.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
            filter_upwards [self_mem_nhdsWithin] with p hp
            have hp1 : p < 1 := hp
            show 0 < 1 - p; linarith only [hp1]
          have hlog_bot : Filter.Tendsto (fun p : ℝ => Real.log (1 - p))
              (nhdsWithin 1 (Set.Iio 1)) Filter.atBot :=
            Real.tendsto_log_nhdsGT_zero.comp h1mp
          have hneg_top : Filter.Tendsto (fun p : ℝ => -Real.log (1 - p))
              (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
            Filter.tendsto_neg_atBot_atTop.comp hlog_bot
          unfold transitZero
          simpa [div_eq_mul_inv] using hneg_top.atTop_mul_const (by positivity : 0 < (2 * α)⁻¹)
        refine Filter.tendsto_atTop_mono' _ ?_ ht0_top
        filter_upwards [hev_pos, hev_lt] with p hp0 hplt
        have htp_pos := t09_transitPlus_pos α K p hα hK hp0 hplt
        have ht0_nn : 0 ≤ transitZero α p := by
          unfold transitZero
          have hlog : Real.log (1 - p) ≤ 0 :=
            Real.log_nonpos (by linarith only [hplt, hpc.2]) (by linarith only [hp0])
          exact div_nonneg (by linarith only [hlog]) (by positivity)
        have htm_nn := (t09_transitMinus_integrable_and_le α K p hα hK hp0).2.1
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        unfold bangBangTime
        nlinarith only [hn1, hn1_nn, htp_pos, ht0_nn, htm_nn]
    have hex_unique : ∃! p : ℝ, p ∈ Set.Ioo 0 (pCrit α K) ∧ bangBangTime α K n p = T := by
      have hev1 := (htend0.eventually (gt_mem_nhds hT)).and (Ioo_mem_nhdsGT hpc.1)
      obtain ⟨p₁, hp₁_ltT, hp₁_mem⟩ := hev1.exists
      have hev2 := (htend_top.eventually (Filter.eventually_gt_atTop T)).and
        (Ioo_mem_nhdsLT hp₁_mem.2)
      obtain ⟨p₂, hp₂_gtT, hp₂_mem⟩ := hev2.exists
      have hp₁₂ : p₁ ≤ p₂ := le_of_lt hp₂_mem.1
      have hsub : Set.Icc p₁ p₂ ⊆ Set.Ioo 0 (pCrit α K) := fun x hx =>
        ⟨lt_of_lt_of_le hp₁_mem.1 hx.1, lt_of_le_of_lt hx.2 hp₂_mem.2⟩
      have hmem_iv : T ∈ Set.Icc (bangBangTime α K n p₁) (bangBangTime α K n p₂) :=
        ⟨le_of_lt hp₁_ltT, le_of_lt hp₂_gtT⟩
      obtain ⟨p, hp_icc, hp_eq⟩ := intermediate_value_Icc hp₁₂ (hcont.mono hsub) hmem_iv
      refine ⟨p, ⟨hsub hp_icc, hp_eq⟩, fun q ⟨hq_mem, hq_eq⟩ => ?_⟩
      exact hmono.injOn hq_mem (hsub hp_icc) (hq_eq.trans hp_eq.symm)
    have hstrict_dom : ∀ p : ℝ, p ∈ Set.Ioo 0 (pCrit α K) → bangBangTime α K n p = T →
        p < 1 - Real.exp (-(2 * α * T / (n : ℝ))) := by
      intro p hp hpeq
      have htp_pos := t09_transitPlus_pos α K p hα hK hp.1 hp.2
      have htm_nn := (t09_transitMinus_integrable_and_le α K p hα hK hp.1).2.1
      have hlt : (n : ℝ) * transitZero α p < T := by
        rw [← hpeq]; unfold bangBangTime
        nlinarith only [hn_pos, hn1_nn, htp_pos, htm_nn]
      unfold transitZero at hlt
      have hlog : -(2 * α * T / (n : ℝ)) < Real.log (1 - p) := by
        have h1 : (n : ℝ) * (-Real.log (1 - p)) < 2 * α * T := by
          have h2 : (n : ℝ) * (-Real.log (1 - p) / (2 * α)) = (n : ℝ) * (-Real.log (1 - p)) / (2 * α) := by ring
          rw [h2, div_lt_iff₀ (by positivity)] at hlt
          linarith only [hlt]
        have h3 : -Real.log (1 - p) < 2 * α * T / (n : ℝ) :=
          (lt_div_iff₀ hn_pos).mpr (by linarith only [h1])
        linarith only [h3]
      have hexp := Real.exp_lt_exp.mpr hlog
      rw [Real.exp_log (by linarith only [hp.2, hpc.2])] at hexp
      linarith only [hexp]
    exact ⟨hmono, hcont, htend0, htend_top, hex_unique, hstrict_dom⟩
  · -- Part 4: Convergence to unconstrained ceiling as K → ∞
    intro α T p n hα hT hn hp0 hp_lt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [this]
    have hp1 : p < 1 := by
      have hexp_pos : 0 < Real.exp (-(2 * α * T / (n : ℝ))) := Real.exp_pos _
      linarith only [hp_lt, hexp_pos]
    have ht0_lt : (n : ℝ) * transitZero α p < T := by
      have h1 : Real.exp (-(2 * α * T / (n : ℝ))) < 1 - p := by linarith only [hp_lt]
      have hlog : -(2 * α * T / (n : ℝ)) < Real.log (1 - p) := by
        rw [← Real.log_exp (-(2 * α * T / (n : ℝ)))]
        exact Real.log_lt_log (Real.exp_pos _) h1
      unfold transitZero
      have h2 : -Real.log (1 - p) < 2 * α * T / (n : ℝ) := by linarith only [hlog]
      have h3 : (n : ℝ) * (-Real.log (1 - p)) < 2 * α * T := by
        have := (lt_div_iff₀ hn_pos).mp h2; linarith only [this]
      calc (n : ℝ) * (-Real.log (1 - p) / (2 * α))
          = (n : ℝ) * (-Real.log (1 - p)) / (2 * α) := by ring
        _ < (2 * α * T) / (2 * α) := div_lt_div_of_pos_right h3 (by positivity)
        _ = T := by field_simp [ne_of_gt hα]
    set gap : ℝ := T - (n : ℝ) * transitZero α p
    have hgap : 0 < gap := by dsimp only [gap]; linarith only [ht0_lt]
    set cp : ℝ := α * ((1 + p) / 2) * ((1 - p) / (2 * p))
    have hcp : 0 < cp := by
      have h1 : 0 < 1 - p := by linarith only [hp1]
      positivity
    set C : ℝ := (n : ℝ) * (1 + 1 / (2 * cp)) + ((n : ℝ) - 1) * ((Real.pi / 4) * Real.sqrt (p / α))
    have hC_pos : 0 < C := by
      have h1 : 0 < (n : ℝ) * (1 + 1 / (2 * cp)) := by positivity
      have h2 : 0 ≤ ((n : ℝ) - 1) * ((Real.pi / 4) * Real.sqrt (p / α)) := by positivity
      dsimp only [C]; linarith only [h1, h2]
    set s0 : ℝ := max (max (Real.sqrt α) (2 * α)) (max (2 / (1 - p)) (2 * C / gap))
    have hs0_pos : 0 < s0 :=
      lt_of_lt_of_le (by positivity : 0 < 2 * α) (le_trans (le_max_right _ _) (le_max_left _ _))
    set K₀ : ℝ := s0 ^ 2 + 1
    refine ⟨K₀, by positivity, fun K hKge => ?_⟩
    have hK_pos : 0 < K := lt_of_lt_of_le (by positivity : 0 < K₀) hKge
    have hsK : s0 < Real.sqrt K := by
      have h1 : s0 ^ 2 < K := by dsimp only [K₀] at hKge; linarith only [hKge]
      calc s0 = Real.sqrt (s0 ^ 2) := (Real.sqrt_sq (le_of_lt hs0_pos)).symm
        _ < Real.sqrt K := Real.sqrt_lt_sqrt (sq_nonneg s0) h1
    have hsqK_pos : 0 < Real.sqrt K := lt_trans hs0_pos hsK
    have hα_le_K : α ≤ K := by
      have h1 : Real.sqrt α ≤ Real.sqrt K :=
        le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hsK)
      have h2 := mul_le_mul h1 h1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt (le_of_lt hα), Real.mul_self_sqrt (le_of_lt hK_pos)] at h2
    have hpc : pCrit α K = 1 := by simp [pCrit, not_lt.mpr hα_le_K]
    have hp_lt_pc : p < pCrit α K := by rw [hpc]; exact hp1
    have h2α_le : 2 * α ≤ Real.sqrt K :=
      le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hsK)
    have hε_le : 1 / Real.sqrt K ≤ (1 - p) / 2 := by
      have h1 : 2 / (1 - p) ≤ Real.sqrt K :=
        le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hsK)
      rw [div_le_div_iff₀ hsqK_pos two_pos]
      have h2 := (div_le_iff₀ (by linarith only [hp1] : 0 < 1 - p)).mp h1
      linarith only [h2]
    set ε : ℝ := 1 / Real.sqrt K
    have hε_pos : 0 < ε := by positivity
    have h1mε_ge0 : 0 ≤ 1 - ε := by linarith only [hε_le, hp0]
    have h1mε_le1 : 1 - ε ≤ 1 := by linarith only [hε_pos]
    -- Bound transitPlus α K p ≤ (1 + 1 / (2 * cp)) / √K
    have htp_ub : transitPlus α K p ≤ (1 + 1 / (2 * cp)) / Real.sqrt K := by
      rw [t09_transitPlus_eq_scaled α K p hp0]
      have hcont : ContinuousOn (fun s => 1 / (2 * t09_Q α K p s)) (Set.Icc 0 1) :=
        continuousOn_const.div (by unfold t09_Q; fun_prop) fun s hs =>
          ne_of_gt (mul_pos two_pos (t09_Q_pos α K p s hα hK_pos hp0 hp_lt_pc hs.2))
      have hint1 : IntervalIntegrable (fun s => 1 / (2 * t09_Q α K p s)) MeasureTheory.volume 0 (1 - ε) :=
        (hcont.mono (Set.Icc_subset_Icc le_rfl h1mε_le1)).intervalIntegrable_of_Icc h1mε_ge0
      have hint2 : IntervalIntegrable (fun s => 1 / (2 * t09_Q α K p s)) MeasureTheory.volume (1 - ε) 1 :=
        (hcont.mono (Set.Icc_subset_Icc h1mε_ge0 le_rfl)).intervalIntegrable_of_Icc h1mε_le1
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hI1 : (∫ s in (0 : ℝ)..(1 - ε), 1 / (2 * t09_Q α K p s)) ≤ 1 / Real.sqrt K := by
        have hconst : ∫ _ in (0 : ℝ)..(1 - ε), (1 / Real.sqrt K) = (1 - ε) * (1 / Real.sqrt K) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        have hmono : (∫ s in (0 : ℝ)..(1 - ε), 1 / (2 * t09_Q α K p s)) ≤
            ∫ _ in (0 : ℝ)..(1 - ε), (1 / Real.sqrt K) := by
          refine intervalIntegral.integral_mono_on h1mε_ge0 hint1 intervalIntegrable_const fun s hs => ?_
          have hQ_ge : Real.sqrt K / 2 ≤ t09_Q α K p s := by
            unfold t09_Q
            have h1ms : ε ≤ 1 - s := by linarith only [hs.2]
            have hKε : K * ε = Real.sqrt K := by
              dsimp only [ε]
              have hne : Real.sqrt K ≠ 0 := ne_of_gt hsqK_pos
              rw [mul_one_div, div_eq_iff hne, Real.mul_self_sqrt (le_of_lt hK_pos)]
            have hKs : Real.sqrt K ≤ K * (1 - s) := by
              rw [← hKε]; exact mul_le_mul_of_nonneg_left h1ms (le_of_lt hK_pos)
            have hαs : α * s ≤ α := mul_le_of_le_one_right (le_of_lt hα) (le_trans hs.2 h1mε_le1)
            have hsq_nn : 0 ≤ α * s ^ 2 / p := by positivity
            linarith only [hKs, hαs, h2α_le, hsq_nn]
          have h2Q : Real.sqrt K ≤ 2 * t09_Q α K p s := by linarith only [hQ_ge]
          exact one_div_le_one_div_of_le hsqK_pos h2Q
        rw [hconst] at hmono
        have hle1 : (1 - ε) * (1 / Real.sqrt K) ≤ 1 / Real.sqrt K := by
          nlinarith only [hε_pos, show 0 < 1 / Real.sqrt K by positivity]
        exact le_trans hmono hle1
      have hI2 : (∫ s in (1 - ε)..1, 1 / (2 * t09_Q α K p s)) ≤ (1 / (2 * cp)) / Real.sqrt K := by
        have hconst : ∫ _ in (1 - ε)..1, (1 / (2 * cp)) = (1 / (2 * cp)) / Real.sqrt K := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          dsimp only [ε]; ring
        rw [← hconst]
        refine intervalIntegral.integral_mono_on h1mε_le1 hint2 intervalIntegrable_const fun s hs => ?_
        have hs_ge : (1 + p) / 2 ≤ s := by linarith only [hs.1, hε_le]
        have hQ_ge : cp ≤ t09_Q α K p s := by
          unfold t09_Q
          have hrew : α * s ^ 2 / p - (α + K) * s + K = K * (1 - s) + α * s * (s / p - 1) := by
            field_simp [ne_of_gt hp0]; ring
          rw [hrew]
          have hK_nn : 0 ≤ K * (1 - s) := mul_nonneg (le_of_lt hK_pos) (by linarith only [hs.2])
          have hsp : (1 - p) / (2 * p) ≤ s / p - 1 := by
            have hdiv : ((1 + p) / 2) / p ≤ s / p := div_le_div_of_nonneg_right hs_ge (le_of_lt hp0)
            have heq : ((1 + p) / 2) / p - 1 = (1 - p) / (2 * p) := by
              field_simp [ne_of_gt hp0]; ring
            linarith only [hdiv, heq]
          have hprod : cp ≤ α * s * (s / p - 1) := by
            dsimp only [cp]
            have h1mp : 0 < 1 - p := by linarith only [hp1]
            have hαs_nn : 0 ≤ α * s := mul_nonneg (le_of_lt hα) (by linarith only [hs_ge, hp0])
            have h1 : α * ((1 + p) / 2) ≤ α * s := mul_le_mul_of_nonneg_left hs_ge (le_of_lt hα)
            exact mul_le_mul h1 hsp (by positivity) hαs_nn
          linarith only [hK_nn, hprod]
        exact one_div_le_one_div_of_le (by positivity) (by linarith only [hQ_ge])
      have hsum : 1 / Real.sqrt K + (1 / (2 * cp)) / Real.sqrt K = (1 + 1 / (2 * cp)) / Real.sqrt K := by ring
      linarith only [hI1, hI2, hsum]
    have htm_ub : transitMinus α K p ≤ ((Real.pi / 4) * Real.sqrt (p / α)) / Real.sqrt K := by
      have h := (t09_transitMinus_integrable_and_le α K p hα hK_pos hp0).2.2
      have hsqrt : Real.sqrt (p / (α * K)) = Real.sqrt (p / α) / Real.sqrt K := by
        rw [show p / (α * K) = (p / α) / K by ring, Real.sqrt_div (by positivity)]
      rw [hsqrt] at h
      linarith only [h, show (Real.pi / 4) * (Real.sqrt (p / α) / Real.sqrt K) =
        ((Real.pi / 4) * Real.sqrt (p / α)) / Real.sqrt K by ring]
    have hC_lt_gap : C / Real.sqrt K < gap := by
      have h1 : 2 * C / gap < Real.sqrt K :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hsK
      rw [div_lt_iff₀ hsqK_pos]
      have h2 := (div_lt_iff₀ hgap).mp h1
      linarith only [h2, hC_pos]
    unfold bangBangTime
    have hA := mul_le_mul_of_nonneg_left htp_ub (le_of_lt hn_pos)
    have hB := mul_le_mul_of_nonneg_left htm_ub hn1_nn
    have hCeq : (n : ℝ) * ((1 + 1 / (2 * cp)) / Real.sqrt K) +
        ((n : ℝ) - 1) * (((Real.pi / 4) * Real.sqrt (p / α)) / Real.sqrt K) = C / Real.sqrt K := by
      dsimp only [C]; ring
    linarith only [hA, hB, hCeq, hC_lt_gap, show gap = T - (n : ℝ) * transitZero α p from rfl]

end CausalLimits
