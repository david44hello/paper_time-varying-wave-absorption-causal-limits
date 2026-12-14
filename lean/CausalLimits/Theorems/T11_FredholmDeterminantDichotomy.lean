-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CausalLimits.Core.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace CausalLimits

/-!
# Proof of T11 — Finite-Time Fredholm Determinant and Constant-Coupling Dichotomy
-/

private lemma t11_integrableOn_of_bdd {a b M : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ t ∈ Set.Icc a b, |f t| ≤ M) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine MeasureTheory.IntegrableOn.of_bound (by simp [Real.volume_Ioc])
    hf_meas.aestronglyMeasurable M ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
  exact hf_bdd t ⟨le_of_lt ht.1, ht.2⟩

private lemma t11_const_fredholmDet (α K T : ℝ) (_hα : 0 < α) (_hK : 0 < K) (_hT : 0 < T) :
    (K ≠ α →
      fredholmDet α T (fun _ => K) =
        Real.exp (-(2 * α * T)) *
          (1 + (α / (α - K)) * (Real.exp (2 * (α - K) * T) - 1))) ∧
    fredholmDet α T (fun _ => α) = Real.exp (-(2 * α * T)) * (1 + 2 * α * T) := by
  refine ⟨?_, ?_⟩
  · intro hne
    unfold fredholmDet
    have hinner : ∀ t : ℝ, 2 * ∫ u in (0 : ℝ)..t, (α - K) = 2 * (α - K) * t := by
      intro t; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    simp_rw [hinner]
    have hαK : α - K ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    let F : ℝ → ℝ := fun t => (1 / (2 * (α - K))) * Real.exp (2 * (α - K) * t)
    have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F (Real.exp (2 * (α - K) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s => 2 * (α - K) * s) (2 * (α - K)) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * (α - K))
      have h2 := h1.exp.const_mul (1 / (2 * (α - K)))
      convert h2 using 1
      field_simp [hαK]
    have hint : ∫ t in (0 : ℝ)..T, Real.exp (2 * (α - K) * t) = F T - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
        (Continuous.intervalIntegrable (by fun_prop) 0 T)
    rw [hint]
    dsimp only [F]
    rw [mul_zero, Real.exp_zero]
    congr 1
    field_simp [hαK]
  · unfold fredholmDet
    have hinner : ∀ t : ℝ, 2 * ∫ u in (0 : ℝ)..t, (α - α) = 0 := by
      intro t; simp
    simp_rw [hinner, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]

theorem t11_fredholm_determinant_and_constant_coupling_dichotomy :
    (∀ (α T : ℝ) (κ : ℝ → ℝ),
      0 < α → 0 < T → ContinuousOn κ (Set.Icc 0 T) →
      let H := fun t => Real.exp (-(∫ u in (0 : ℝ)..t, (α + κ u)))
      let h := fun t => Real.sqrt (2 * α) * H t
      let g := fun t => -Real.sqrt (2 * α) * Real.exp (∫ u in (0 : ℝ)..t, (α - κ u))
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        ∫ u in (0 : ℝ)..s, 2 * (α + κ u) * (H u) ^ (-2 : ℤ) = (H s) ^ (-2 : ℤ) - 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        -g t + ∫ u in (0 : ℝ)..t, 2 * α * (H t / H u) * g u = h t) ∧
      (∫ t in (0 : ℝ)..T, g t ^ 2) =
        2 * α * ∫ t in (0 : ℝ)..T, Real.exp (2 * ∫ u in (0 : ℝ)..t, (α - κ u))) ∧
    (∀ (α K T : ℝ) (κ : ℝ → ℝ),
      0 < α → 0 < K → 0 < T →
      Measurable κ → (∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ κ t ∧ κ t ≤ K) →
      0 < fredholmDet α T (fun _ => K) ∧
      fredholmDet α T (fun _ => K) ≤ fredholmDet α T κ ∧
      fredholmDet α T κ ≤ 1 ∧
      fredholmLogBudget α T κ ≤ fredholmLogBudget α T (fun _ => K) ∧
      fredholmLogBudget α T (fun _ => K) < 2 * α * T ∧
      (0 < MeasureTheory.volume {t ∈ Set.Icc (0 : ℝ) T | κ t < K} →
        fredholmDet α T (fun _ => K) < fredholmDet α T κ ∧
        fredholmLogBudget α T κ < fredholmLogBudget α T (fun _ => K))) ∧
    (∀ (α K T : ℝ), 0 < α → 0 < K → 0 < T →
      (K ≠ α →
        fredholmDet α T (fun _ => K) =
          Real.exp (-(2 * α * T)) *
            (1 + (α / (α - K)) * (Real.exp (2 * (α - K) * T) - 1))) ∧
      fredholmDet α T (fun _ => α) = Real.exp (-(2 * α * T)) * (1 + 2 * α * T)) := by
  refine ⟨?_, ?_, t11_const_fredholmDet⟩
  · -- Part 1: Volterra kernel energy identity, inverse, and L² norm
    intro α T κ hα hT hκ_cont
    dsimp only
    set H : ℝ → ℝ := fun t => Real.exp (-(∫ u in (0 : ℝ)..t, (α + κ u)))
    set h : ℝ → ℝ := fun t => Real.sqrt (2 * α) * H t
    set g : ℝ → ℝ := fun t => -Real.sqrt (2 * α) * Real.exp (∫ u in (0 : ℝ)..t, (α - κ u))
    have hcont_add : ContinuousOn (fun u => α + κ u) (Set.Icc 0 T) :=
      continuousOn_const.add hκ_cont
    have hcont_sub : ContinuousOn (fun u => α - κ u) (Set.Icc 0 T) :=
      continuousOn_const.sub hκ_cont
    have hint_add : ∀ s ∈ Set.Icc (0 : ℝ) T, IntervalIntegrable (fun u => α + κ u) MeasureTheory.volume 0 s :=
      fun s hs => (hcont_add.mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    have hint_sub : ∀ s ∈ Set.Icc (0 : ℝ) T, IntervalIntegrable (fun u => α - κ u) MeasureTheory.volume 0 s :=
      fun s hs => (hcont_sub.mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    -- Extend κ continuously to ℝ by clamping to [0, T] so HasDerivAt holds two-sided at 0 and T
    let κext : ℝ → ℝ := fun u => κ (max 0 (min T u))
    have hκext_cont : Continuous κext :=
      hκ_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun u =>
        ⟨le_max_left _ _, max_le (le_of_lt hT) (min_le_left _ _)⟩
    have hκext_eq : ∀ u ∈ Set.Icc (0 : ℝ) T, κext u = κ u := fun u hu => by
      dsimp only [κext]; rw [min_eq_right hu.2, max_eq_right hu.1]
    have hint_add_ext : ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∫ u in (0 : ℝ)..t, (α + κ u) = ∫ u in (0 : ℝ)..t, (α + κext u) := by
      intro t ht
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le ht.1] at hu
      rw [hκext_eq u ⟨hu.1, le_trans hu.2 ht.2⟩]
    have hH_neg2 : ∀ u : ℝ, (H u) ^ (-2 : ℤ) = Real.exp (2 * ∫ v in (0 : ℝ)..u, (α + κ v)) := by
      intro u
      dsimp only [H]
      rw [zpow_neg, zpow_two, ← Real.exp_add, ← Real.exp_neg]
      congr 1; ring
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      let F : ℝ → ℝ := fun t => Real.exp (2 * ∫ u in (0 : ℝ)..t, (α + κext u))
      have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
          HasDerivAt F (2 * (α + κext t) * F t) t := by
        intro t _
        have hint_d : HasDerivAt (fun r => ∫ u in (0 : ℝ)..r, (α + κext u)) (α + κext t) t :=
          intervalIntegral.integral_hasDerivAt_right
            ((continuous_const.add hκext_cont).intervalIntegrable 0 t)
            ((continuous_const.add hκext_cont).stronglyMeasurableAtFilter _ _)
            (continuous_const.add hκext_cont).continuousAt
        have h2d := (hint_d.const_mul 2).exp
        convert h2d using 1; ring
      have hF_cont : Continuous (fun u => 2 * (α + κext u) * F u) :=
        (continuous_const.mul (continuous_const.add hκext_cont)).mul
          (Real.continuous_exp.comp (continuous_const.mul
            (intervalIntegral.continuous_primitive
              (fun a b => (continuous_const.add hκext_cont).intervalIntegrable a b) 0)))
      have hftc : ∫ u in (0 : ℝ)..s, 2 * (α + κext u) * F u = F s - F 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hF_cont.intervalIntegrable 0 s)
      have hlhs : ∫ u in (0 : ℝ)..s, 2 * (α + κ u) * (H u) ^ (-2 : ℤ) =
          ∫ u in (0 : ℝ)..s, 2 * (α + κext u) * F u := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hs.1] at hu
        have huT : u ∈ Set.Icc (0 : ℝ) T := ⟨hu.1, le_trans hu.2 hs.2⟩
        rw [hH_neg2 u, hκext_eq u huT, hint_add_ext u huT]
      rw [hlhs, hftc, hH_neg2 s, hint_add_ext s hs]
      dsimp only [F]
      rw [intervalIntegral.integral_same, mul_zero, Real.exp_zero]
    · intro t ht
      have hsum_int : ∀ u ∈ Set.Icc (0 : ℝ) t,
          (∫ v in (0 : ℝ)..u, (α + κ v)) + (∫ v in (0 : ℝ)..u, (α - κ v)) = 2 * α * u := by
        intro u hu
        have huT : u ∈ Set.Icc (0 : ℝ) T := ⟨hu.1, le_trans hu.2 ht.2⟩
        rw [← intervalIntegral.integral_add (hint_add u huT) (hint_sub u huT)]
        have hpt : ∀ v : ℝ, (α + κ v) + (α - κ v) = 2 * α := fun v => by ring
        simp_rw [hpt, intervalIntegral.integral_const, smul_eq_mul]; ring
      have hterm : ∀ u ∈ Set.uIcc (0 : ℝ) t,
          2 * α * (H t / H u) * g u = (-Real.sqrt (2 * α) * H t) * (2 * α * Real.exp (2 * α * u)) := by
        intro u hu
        rw [Set.uIcc_of_le ht.1] at hu
        dsimp only [H, g]
        rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg]
        have hcomb : Real.exp (∫ v in (0 : ℝ)..u, (α + κ v)) *
            Real.exp (∫ v in (0 : ℝ)..u, (α - κ v)) = Real.exp (2 * α * u) := by
          rw [← Real.exp_add, hsum_int u hu]
        calc 2 * α * (Real.exp (-(∫ v in (0 : ℝ)..t, (α + κ v))) *
                Real.exp (∫ v in (0 : ℝ)..u, (α + κ v))) *
              (-Real.sqrt (2 * α) * Real.exp (∫ v in (0 : ℝ)..u, (α - κ v)))
            = (-Real.sqrt (2 * α) * Real.exp (-(∫ v in (0 : ℝ)..t, (α + κ v)))) *
              (2 * α * (Real.exp (∫ v in (0 : ℝ)..u, (α + κ v)) *
                Real.exp (∫ v in (0 : ℝ)..u, (α - κ v)))) := by ring
          _ = _ := by rw [hcomb]
      rw [intervalIntegral.integral_congr hterm, intervalIntegral.integral_const_mul]
      have hexp_int : ∫ u in (0 : ℝ)..t, 2 * α * Real.exp (2 * α * u) = Real.exp (2 * α * t) - 1 := by
        have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t,
            HasDerivAt (fun s => Real.exp (2 * α * s)) (2 * α * Real.exp (2 * α * u)) u := by
          intro u _
          have h1 : HasDerivAt (fun s => 2 * α * s) (2 * α) u := by
            simpa using (hasDerivAt_id u).const_mul (2 * α)
          convert h1.exp using 1; ring
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) 0 t)
        simpa using hftc
      rw [hexp_int]
      have hg_eq : -g t = Real.sqrt (2 * α) * H t * Real.exp (2 * α * t) := by
        dsimp only [g, H]
        rw [neg_mul, neg_neg, mul_assoc, ← Real.exp_add]
        congr 2
        have := hsum_int t ⟨ht.1, le_rfl⟩
        linarith only [this]
      rw [hg_eq]; ring
    · have hpt : (fun t => g t ^ 2) = fun t => (2 * α) * Real.exp (2 * ∫ u in (0 : ℝ)..t, (α - κ u)) := by
        funext t
        dsimp only [g]
        rw [mul_pow, neg_sq, Real.sq_sqrt (by linarith only [hα]), ← Real.exp_nat_mul]
        push_cast; rfl
      rw [hpt, intervalIntegral.integral_const_mul]
  · -- Part 2: Global optimality and strict uniqueness of constant coupling κ ≡ K
    intro α K T κ hα hK hT hκ_meas hκ_bnd
    have hκ_int : ∀ t ∈ Set.Icc (0 : ℝ) T,
        IntervalIntegrable (fun u => α - κ u) MeasureTheory.volume 0 t := by
      intro t ht
      refine t11_integrableOn_of_bdd ht.1 (measurable_const.sub hκ_meas) (M := α + K) ?_
      intro u hu
      have huT : u ∈ Set.Icc 0 T := ⟨hu.1, le_trans hu.2 ht.2⟩
      rw [abs_le]
      exact ⟨by linarith only [(hκ_bnd u huT).2, hα], by linarith only [(hκ_bnd u huT).1, hK]⟩
    have hK_int : ∀ t ∈ Set.Icc (0 : ℝ) T,
        IntervalIntegrable (fun _ => α - K) MeasureTheory.volume 0 t :=
      fun t _ => intervalIntegrable_const
    have hinner_le : ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∫ u in (0 : ℝ)..t, (α - K) ≤ ∫ u in (0 : ℝ)..t, (α - κ u) := by
      intro t ht
      refine intervalIntegral.integral_mono_on ht.1 (hK_int t ht) (hκ_int t ht) fun u hu => ?_
      have huT : u ∈ Set.Icc 0 T := ⟨hu.1, le_trans hu.2 ht.2⟩
      linarith only [(hκ_bnd u huT).2]
    have hinner_ub : ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∫ u in (0 : ℝ)..t, (α - κ u) ≤ α * t := by
      intro t ht
      have h1 : ∫ u in (0 : ℝ)..t, (α - κ u) ≤ ∫ _u in (0 : ℝ)..t, α :=
        intervalIntegral.integral_mono_on ht.1 (hκ_int t ht) intervalIntegrable_const fun u hu => by
          have huT : u ∈ Set.Icc 0 T := ⟨hu.1, le_trans hu.2 ht.2⟩
          linarith only [(hκ_bnd u huT).1]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      linarith only [h1]
    have hcont_κ : ContinuousOn (fun t => Real.exp (2 * ∫ u in (0 : ℝ)..t, (α - κ u))) (Set.Icc 0 T) := by
      have hprim : ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, (α - κ u)) (Set.uIcc 0 T) :=
        intervalIntegral.continuousOn_primitive_interval' (hκ_int T ⟨le_of_lt hT, le_rfl⟩)
          Set.left_mem_uIcc
      rw [Set.uIcc_of_le (le_of_lt hT)] at hprim
      exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hprim)
    have hcont_K : ContinuousOn (fun t => Real.exp (2 * ∫ u in (0 : ℝ)..t, (α - K))) (Set.Icc 0 T) := by
      have hprim : ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, (α - K)) (Set.uIcc 0 T) :=
        intervalIntegral.continuousOn_primitive_interval' (hK_int T ⟨le_of_lt hT, le_rfl⟩)
          Set.left_mem_uIcc
      rw [Set.uIcc_of_le (le_of_lt hT)] at hprim
      exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hprim)
    have houter_K_pos : 0 < ∫ t in (0 : ℝ)..T, Real.exp (2 * ∫ u in (0 : ℝ)..t, (α - K)) := by
      calc (0 : ℝ) = ∫ _t in (0 : ℝ)..T, (0 : ℝ) := by simp
        _ < ∫ t in (0 : ℝ)..T, Real.exp (2 * ∫ u in (0 : ℝ)..t, (α - K)) :=
          intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
            continuousOn_const hcont_K (fun t _ => le_of_lt (Real.exp_pos _))
            ⟨0, ⟨le_rfl, le_of_lt hT⟩, Real.exp_pos _⟩
    have houter_le :
        (∫ t in (0 : ℝ)..T, Real.exp (2 * ∫ u in (0 : ℝ)..t, (α - K))) ≤
        (∫ t in (0 : ℝ)..T, Real.exp (2 * ∫ u in (0 : ℝ)..t, (α - κ u))) :=
      intervalIntegral.integral_mono_on (le_of_lt hT)
        (hcont_K.intervalIntegrable_of_Icc (le_of_lt hT))
        (hcont_κ.intervalIntegrable_of_Icc (le_of_lt hT))
        fun t ht => Real.exp_le_exp.mpr (by linarith only [hinner_le t ht])
    have hdetK_pos : 0 < fredholmDet α T (fun _ => K) := by
      unfold fredholmDet
      exact mul_pos (Real.exp_pos _) (by nlinarith only [hα, houter_K_pos])
    have hdet_le : fredholmDet α T (fun _ => K) ≤ fredholmDet α T κ := by
      unfold fredholmDet
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hα, houter_le]) (le_of_lt (Real.exp_pos _))
    have hdet_le1 : fredholmDet α T κ ≤ 1 := by
      unfold fredholmDet
      have houter_ub : (∫ t in (0 : ℝ)..T, Real.exp (2 * ∫ u in (0 : ℝ)..t, (α - κ u))) ≤
          ∫ t in (0 : ℝ)..T, Real.exp (2 * α * t) :=
        intervalIntegral.integral_mono_on (le_of_lt hT)
          (hcont_κ.intervalIntegrable_of_Icc (le_of_lt hT))
          (Continuous.intervalIntegrable (by fun_prop) 0 T)
          fun t ht => Real.exp_le_exp.mpr (by linarith only [hinner_ub t ht])
      have hexp_eval : 2 * α * ∫ t in (0 : ℝ)..T, Real.exp (2 * α * t) = Real.exp (2 * α * T) - 1 := by
        rw [← intervalIntegral.integral_const_mul]
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T,
            HasDerivAt (fun s => Real.exp (2 * α * s)) (2 * α * Real.exp (2 * α * t)) t := by
          intro t _
          have h1 : HasDerivAt (fun s => 2 * α * s) (2 * α) t := by
            simpa using (hasDerivAt_id t).const_mul (2 * α)
          convert h1.exp using 1; ring
        simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) 0 T)
      have hbrack : 1 + 2 * α * ∫ t in (0 : ℝ)..T, Real.exp (2 * ∫ u in (0 : ℝ)..t, (α - κ u)) ≤
          Real.exp (2 * α * T) := by
        nlinarith only [hα, houter_ub, hexp_eval]
      calc Real.exp (-(2 * α * T)) *
              (1 + 2 * α * ∫ t in (0 : ℝ)..T, Real.exp (2 * ∫ u in (0 : ℝ)..t, (α - κ u)))
          ≤ Real.exp (-(2 * α * T)) * Real.exp (2 * α * T) :=
            mul_le_mul_of_nonneg_left hbrack (le_of_lt (Real.exp_pos _))
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hlog_le : fredholmLogBudget α T κ ≤ fredholmLogBudget α T (fun _ => K) := by
      unfold fredholmLogBudget
      linarith [Real.log_le_log hdetK_pos hdet_le]
    have hlog_lt : fredholmLogBudget α T (fun _ => K) < 2 * α * T := by
      unfold fredholmLogBudget fredholmDet
      have hbrack_gt1 : 1 < 1 + 2 * α * ∫ t in (0 : ℝ)..T, Real.exp (2 * ∫ u in (0 : ℝ)..t, (α - K)) := by
        nlinarith only [hα, houter_K_pos]
      rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (by linarith only [hbrack_gt1]), Real.log_exp]
      have hlog_pos : 0 < Real.log (1 + 2 * α * ∫ t in (0 : ℝ)..T, Real.exp (2 * ∫ u in (0 : ℝ)..t, (α - K))) :=
        Real.log_pos hbrack_gt1
      linarith only [hlog_pos]
    refine ⟨hdetK_pos, hdet_le, hdet_le1, hlog_le, hlog_lt, ?_⟩
    intro hvol_pos
    have hinner_strict : ∫ u in (0 : ℝ)..T, (α - K) < ∫ u in (0 : ℝ)..T, (α - κ u) := by
      rw [← sub_pos, ← intervalIntegral.integral_sub (hκ_int T ⟨le_of_lt hT, le_rfl⟩) (hK_int T ⟨le_of_lt hT, le_rfl⟩)]
      have hdiff_eq : (fun u => (α - κ u) - (α - K)) = fun u => K - κ u := by funext u; ring
      rw [hdiff_eq, intervalIntegral.integral_of_le (le_of_lt hT)]
      have hdiff_int : MeasureTheory.IntegrableOn (fun u => K - κ u) (Set.Ioc 0 T) MeasureTheory.volume := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hT)]
        have := (hκ_int T ⟨le_of_lt hT, le_rfl⟩).sub (hK_int T ⟨le_of_lt hT, le_rfl⟩)
        simpa [hdiff_eq] using this
      have hdiff_nn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 T)] (fun u => K - κ u) := by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
        show (0 : ℝ) ≤ K - κ u
        linarith only [(hκ_bnd u ⟨le_of_lt hu.1, hu.2⟩).2]
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hdiff_nn hdiff_int]
      have hsub : {t ∈ Set.Icc (0 : ℝ) T | κ t < K} \ {0} ⊆
          Function.support (fun u => K - κ u) ∩ Set.Ioc 0 T := by
        intro u hu
        refine ⟨?_, ?_, hu.1.1.2⟩
        · simp only [Function.mem_support, ne_eq]
          linarith only [hu.1.2]
        · exact lt_of_le_of_ne hu.1.1.1 (Ne.symm hu.2)
      have hzero_vol : MeasureTheory.volume ({0} : Set ℝ) = 0 := MeasureTheory.measure_singleton 0
      have hdiff_pos : 0 < MeasureTheory.volume ({t ∈ Set.Icc (0 : ℝ) T | κ t < K} \ {0}) := by
        rw [MeasureTheory.measure_sdiff_null hzero_vol]; exact hvol_pos
      exact lt_of_lt_of_le hdiff_pos (MeasureTheory.measure_mono hsub)
    have houter_lt :
        (∫ t in (0 : ℝ)..T, Real.exp (2 * ∫ u in (0 : ℝ)..t, (α - K))) <
        (∫ t in (0 : ℝ)..T, Real.exp (2 * ∫ u in (0 : ℝ)..t, (α - κ u))) :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
        hcont_K hcont_κ
        (fun t ht => Real.exp_le_exp.mpr (by linarith only [hinner_le t ⟨le_of_lt ht.1, ht.2⟩]))
        ⟨T, ⟨le_of_lt hT, le_rfl⟩, Real.exp_lt_exp.mpr (by linarith only [hinner_strict])⟩
    have hdet_lt : fredholmDet α T (fun _ => K) < fredholmDet α T κ := by
      unfold fredholmDet
      exact mul_lt_mul_of_pos_left (by nlinarith only [hα, houter_lt]) (Real.exp_pos _)
    refine ⟨hdet_lt, ?_⟩
    unfold fredholmLogBudget
    linarith [Real.log_lt_log hdetK_pos hdet_lt]

end CausalLimits
