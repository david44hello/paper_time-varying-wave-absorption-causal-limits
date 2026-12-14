-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CausalLimits.Core.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace CausalLimits

open MeasureTheory Set Filter

private lemma switched_transformer_balance (α T : ℝ) (κ f x z dz : ℝ → ℝ)
    (hα : 0 < α) (_hT : 0 < T)
    (hκ : ContinuousOn κ (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (hx : ContinuousOn x (Icc 0 T)) (hz : ContinuousOn z (Icc 0 T))
    (_hdz : ContinuousOn dz (Icc 0 T))
    (hode : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ κ t ∧ HasDerivAt z (dz t) t ∧
      dz t = -(α + κ t) * z t + Real.sqrt (2 * κ t) * f t + Real.sqrt (2 * α) * x t) :
    let b := fun t => -f t + Real.sqrt (2 * κ t) * z t
    let y := fun t => -x t + Real.sqrt (2 * α) * z t
    (∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt (fun s => z s ^ 2) (f t ^ 2 + x t ^ 2 - b t ^ 2 - y t ^ 2) t) ∧
    (z 0 = 0 → ∀ t ∈ Icc (0 : ℝ) T,
      z t ^ 2 + ∫ u in (0 : ℝ)..t, (b u ^ 2 + y u ^ 2) =
        ∫ u in (0 : ℝ)..t, (f u ^ 2 + x u ^ 2) ∧
      (f = 0 → (x t + y t) ^ 2 / (2 * α) ≤ ∫ u in (0 : ℝ)..t, (x u ^ 2 - y u ^ 2))) := by
  intro b y
  have hderiv : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt (fun s => z s ^ 2) (f t ^ 2 + x t ^ 2 - b t ^ 2 - y t ^ 2) t := by
    intro t ht
    rcases hode t ht with ⟨hκt, hzt, heq⟩
    have hpow : HasDerivAt (fun s => z s ^ 2) (2 * z t * dz t) t := by
      have hmul := hzt.fun_mul hzt
      have heq_sq : (fun s => z s * z s) = (fun s => z s ^ 2) := by ext s; ring
      rw [heq_sq] at hmul
      convert hmul using 1; ring
    have halg : 2 * z t * dz t = f t ^ 2 + x t ^ 2 - b t ^ 2 - y t ^ 2 := by
      simp only [b, y, heq]
      have hsqκ : Real.sqrt (2 * κ t) ^ 2 = 2 * κ t := Real.sq_sqrt (by linarith)
      have hsqα : Real.sqrt (2 * α) ^ 2 = 2 * α := Real.sq_sqrt (by linarith)
      linear_combination z t ^ 2 * hsqκ + z t ^ 2 * hsqα
    rwa [halg] at hpow
  refine ⟨hderiv, ?_⟩
  intro hz0 t ht
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hb_cont : ContinuousOn b (Icc 0 t) :=
    (hf.mono hsub).neg.add (((hκ.mono hsub).const_mul 2).sqrt.mul (hz.mono hsub))
  have hy_cont : ContinuousOn y (Icc 0 t) :=
    (hx.mono hsub).neg.add (continuousOn_const.mul (hz.mono hsub))
  have hfx_int : IntervalIntegrable (fun u => f u ^ 2 + x u ^ 2) volume 0 t :=
    (((hf.mono hsub).pow 2).add ((hx.mono hsub).pow 2)).intervalIntegrable_of_Icc ht.1
  have hby_int : IntervalIntegrable (fun u => b u ^ 2 + y u ^ 2) volume 0 t :=
    ((hb_cont.pow 2).add (hy_cont.pow 2)).intervalIntegrable_of_Icc ht.1
  have hdiff_int : IntervalIntegrable (fun u => f u ^ 2 + x u ^ 2 - b u ^ 2 - y u ^ 2) volume 0 t := by
    have : (fun u => f u ^ 2 + x u ^ 2 - b u ^ 2 - y u ^ 2) =
        fun u => (f u ^ 2 + x u ^ 2) - (b u ^ 2 + y u ^ 2) := by
      ext u; ring
    rw [this]
    exact hfx_int.sub hby_int
  have hftc : ∫ u in (0 : ℝ)..t, (f u ^ 2 + x u ^ 2 - b u ^ 2 - y u ^ 2) =
      z t ^ 2 - z 0 ^ 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => z s ^ 2) ?_ hdiff_int
    intro u hu
    rw [Set.uIcc_of_le ht.1] at hu
    exact hderiv u (hsub hu)
  have hsplit : ∫ u in (0 : ℝ)..t, (f u ^ 2 + x u ^ 2 - b u ^ 2 - y u ^ 2) =
      (∫ u in (0 : ℝ)..t, (f u ^ 2 + x u ^ 2)) - ∫ u in (0 : ℝ)..t, (b u ^ 2 + y u ^ 2) := by
    have : (fun u => f u ^ 2 + x u ^ 2 - b u ^ 2 - y u ^ 2) =
        fun u => (f u ^ 2 + x u ^ 2) - (b u ^ 2 + y u ^ 2) := by
      ext u; ring
    rw [this, intervalIntegral.integral_sub hfx_int hby_int]
  have hbal : z t ^ 2 + ∫ u in (0 : ℝ)..t, (b u ^ 2 + y u ^ 2) =
      ∫ u in (0 : ℝ)..t, (f u ^ 2 + x u ^ 2) := by
    rw [hz0, zero_pow two_ne_zero, sub_zero] at hftc
    linarith
  refine ⟨hbal, ?_⟩
  intro hf0
  have hxy_eq : (x t + y t) ^ 2 / (2 * α) = z t ^ 2 := by
    simp only [y]
    have : x t + (-x t + Real.sqrt (2 * α) * z t) = Real.sqrt (2 * α) * z t := by ring
    rw [this, mul_pow, Real.sq_sqrt (by linarith)]
    field_simp [ne_of_gt hα]
  rw [hxy_eq]
  have hby_nonneg : 0 ≤ ∫ u in (0 : ℝ)..t, b u ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
  have hb_int : IntervalIntegrable (fun u => b u ^ 2) volume 0 t :=
    (hb_cont.pow 2).intervalIntegrable_of_Icc ht.1
  have hy_int : IntervalIntegrable (fun u => y u ^ 2) volume 0 t :=
    (hy_cont.pow 2).intervalIntegrable_of_Icc ht.1
  have hx_int : IntervalIntegrable (fun u => x u ^ 2) volume 0 t :=
    ((hx.mono hsub).pow 2).intervalIntegrable_of_Icc ht.1
  have hfx_eq : ∫ u in (0 : ℝ)..t, (f u ^ 2 + x u ^ 2) = ∫ u in (0 : ℝ)..t, x u ^ 2 := by
    simp [hf0]
  rw [hfx_eq, intervalIntegral.integral_add hb_int hy_int] at hbal
  rw [intervalIntegral.integral_sub hx_int hy_int]
  linarith

private lemma slot_kernels_and_limits (α T : ℝ) (n : ℕ) (p : Fin n → ℝ)
    (hα : 0 < α) (_hT : 0 < T)
    (hp : ∀ j : Fin n, 0 < p j ∧ p j < 1)
    (hsum : (∑ j : Fin n, -Real.log (1 - p j)) < 2 * α * T) :
    let tRel := fun j => -Real.log (1 - p j) / (2 * α)
    (∑ j : Fin n, tRel j) < T ∧
    (∀ j : Fin n,
      ∫ u in (0 : ℝ)..(tRel j), (Real.sqrt (2 * α) * Real.exp (-(α * u))) ^ 2 = p j) ∧
    (∀ K ε : ℝ, 0 < K → 0 < ε →
      ∫ u in (0 : ℝ)..ε,
        (Real.sqrt (2 * K) * Real.exp (-((K + α) * (ε - u)))) ^ 2 =
          (K / (K + α)) * (1 - Real.exp (-(2 * (K + α) * ε)))) ∧
    Filter.Tendsto
      (fun ε : ℝ =>
        (ε ^ (-2 : ℤ) / (ε ^ (-2 : ℤ) + α)) *
          (1 - Real.exp (-(2 * (ε ^ (-2 : ℤ) + α) * ε))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
    Filter.Tendsto
      (fun ε : ℝ =>
        2 * α * (n : ℝ) * ε +
          Real.exp (-(2 * (ε ^ (-2 : ℤ) + α) * ε)) * (∑ j : Fin n, p j))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro tRel
  have ht_sum : (∑ j : Fin n, tRel j) < T := by
    simp only [tRel, ← Finset.sum_div]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hrel : ∀ j : Fin n,
      ∫ u in (0 : ℝ)..(tRel j), (Real.sqrt (2 * α) * Real.exp (-(α * u))) ^ 2 = p j := by
    intro j
    have h1pj : 0 < 1 - p j := by linarith [(hp j).2]
    have heq_fn : (fun u => (Real.sqrt (2 * α) * Real.exp (-(α * u))) ^ 2) =
        fun u => 2 * α * Real.exp (-(2 * α * u)) := by
      ext u
      rw [mul_pow, Real.sq_sqrt (by linarith), sq, ← Real.exp_add]
      congr 2; ring
    rw [heq_fn]
    have hftc : ∫ u in (0 : ℝ)..(tRel j), 2 * α * Real.exp (-(2 * α * u)) =
        (-Real.exp (-(2 * α * tRel j))) - (-Real.exp (-(2 * α * 0))) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => -Real.exp (-(2 * α * s))) ?_ ?_
      · intro u _
        have hd1 : HasDerivAt (fun s => -(2 * α * s)) (-(2 * α)) u := by
          simpa using ((hasDerivAt_id u).const_mul (2 * α)).fun_neg
        have hd2 := hd1.exp.fun_neg
        convert hd2 using 1; ring
      · exact (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_const.mul continuous_id).neg))).intervalIntegrable 0 (tRel j)
    rw [hftc]
    have hexp_val : -(2 * α * tRel j) = Real.log (1 - p j) := by
      simp only [tRel]
      field_simp [ne_of_gt hα]
    rw [hexp_val, Real.exp_log h1pj]
    simp
  have hchg : ∀ K ε : ℝ, 0 < K → 0 < ε →
      ∫ u in (0 : ℝ)..ε,
        (Real.sqrt (2 * K) * Real.exp (-((K + α) * (ε - u)))) ^ 2 =
          (K / (K + α)) * (1 - Real.exp (-(2 * (K + α) * ε))) := by
    intro K ε hK hε
    have heq_fn : (fun u => (Real.sqrt (2 * K) * Real.exp (-((K + α) * (ε - u)))) ^ 2) =
        fun u => 2 * K * Real.exp (-(2 * (K + α) * (ε - u))) := by
      ext u
      rw [mul_pow, Real.sq_sqrt (by linarith), sq, ← Real.exp_add]
      congr 2; ring
    rw [heq_fn]
    have hKA : 0 < K + α := by linarith
    have hftc : ∫ u in (0 : ℝ)..ε, 2 * K * Real.exp (-(2 * (K + α) * (ε - u))) =
        ((K / (K + α)) * Real.exp (-(2 * (K + α) * (ε - ε)))) -
        ((K / (K + α)) * Real.exp (-(2 * (K + α) * (ε - 0)))) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => (K / (K + α)) * Real.exp (-(2 * (K + α) * (ε - s)))) ?_ ?_
      · intro u _
        have hd1 : HasDerivAt (fun s => -(2 * (K + α) * (ε - s))) (2 * (K + α)) u := by
          have hsub : HasDerivAt (fun s => ε - s) (-1) u := by
            simpa using (hasDerivAt_const u ε).fun_sub (hasDerivAt_id u)
          convert (hsub.const_mul (2 * (K + α))).fun_neg using 1; ring
        have hd2 := hd1.exp.const_mul (K / (K + α))
        convert hd2 using 1
        field_simp [ne_of_gt hKA]
      · exact (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_const.sub continuous_id)).neg))).intervalIntegrable 0 ε
    rw [hftc]
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one, sub_zero]
    ring
  -- Limits as ε → 0⁺
  have hinv_top : Tendsto (fun ε : ℝ => ε⁻¹) (nhdsWithin 0 (Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero
  have hexp_zero : Tendsto (fun ε : ℝ => Real.exp (-(2 * (ε ^ (-2 : ℤ) + α) * ε)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have harg : Tendsto (fun ε : ℝ => -(2 * (ε ^ (-2 : ℤ) + α) * ε))
        (nhdsWithin 0 (Ioi 0)) atBot := by
      have hev : (fun ε : ℝ => -(2 * (ε ^ (-2 : ℤ) + α) * ε)) =ᶠ[nhdsWithin 0 (Ioi 0)]
          fun ε : ℝ => -(2 * ε⁻¹ + 2 * α * ε) := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hεne : ε ≠ 0 := ne_of_gt hε
        rw [zpow_neg, zpow_two]
        field_simp [hεne]
      rw [tendsto_congr' hev]
      refine Filter.tendsto_neg_atTop_atBot.comp ?_
      have h2inv : Tendsto (fun ε : ℝ => 2 * ε⁻¹) (nhdsWithin 0 (Ioi 0)) atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) hinv_top
      have h2α : Tendsto (fun ε : ℝ => 2 * α * ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have hcont : ContinuousAt (fun ε : ℝ => 2 * α * ε) 0 :=
          continuousAt_const.mul continuousAt_id
        simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      exact h2inv.atTop_add h2α
    exact Real.tendsto_exp_atBot.comp harg
  have hfrac_one : Tendsto (fun ε : ℝ => ε ^ (-2 : ℤ) / (ε ^ (-2 : ℤ) + α))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hev : (fun ε : ℝ => ε ^ (-2 : ℤ) / (ε ^ (-2 : ℤ) + α)) =ᶠ[nhdsWithin 0 (Ioi 0)]
        fun ε : ℝ => 1 / (1 + α * ε ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεne : ε ≠ 0 := ne_of_gt hε
      have hden : 1 + α * ε ^ 2 ≠ 0 := by positivity
      rw [zpow_neg, zpow_two]
      field_simp [hεne, hden]
    rw [tendsto_congr' hev]
    have hcont : ContinuousAt (fun ε : ℝ => 1 / (1 + α * ε ^ 2)) 0 := by
      refine continuousAt_const.div ?_ (by simp)
      exact continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto
      (fun ε : ℝ =>
        (ε ^ (-2 : ℤ) / (ε ^ (-2 : ℤ) + α)) *
          (1 - Real.exp (-(2 * (ε ^ (-2 : ℤ) + α) * ε))))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    simpa using hfrac_one.mul (tendsto_const_nhds.sub hexp_zero)
  have hlim2 : Tendsto
      (fun ε : ℝ =>
        2 * α * (n : ℝ) * ε +
          Real.exp (-(2 * (ε ^ (-2 : ℤ) + α) * ε)) * (∑ j : Fin n, p j))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hlin : Tendsto (fun ε : ℝ => 2 * α * (n : ℝ) * ε)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hcont : ContinuousAt (fun ε : ℝ => 2 * α * (n : ℝ) * ε) 0 :=
        continuousAt_const.mul continuousAt_id
      simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using hlin.add (hexp_zero.mul_const (∑ j : Fin n, p j))
  exact ⟨ht_sum, hrel, hchg, hlim1, hlim2⟩

private lemma n_mode_supremum (α T : ℝ) (n : ℕ) (hn : 0 < n) (hα : 0 < α) (hT : 0 < T) :
    (∀ (p : Fin n → ℝ), Antitone p → (∀ j, 0 ≤ p j ∧ p j < 1) →
      (∑ j : Fin n, -Real.log (1 - p j)) ≤ 2 * α * T →
      p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ 1 - Real.exp (-(2 * α * T / (n : ℝ)))) ∧
    (∀ η : ℝ, 0 < η →
      let p₀ := max 0 (1 - Real.exp (-(2 * α * T / (n : ℝ))) - η)
      0 ≤ p₀ ∧ p₀ < 1 ∧ (n : ℝ) * (-Real.log (1 - p₀)) < 2 * α * T) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · intro p hanti hp hsum
    set last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hle_all : ∀ j : Fin n, -Real.log (1 - p last) ≤ -Real.log (1 - p j) := by
      intro j
      have hj : j ≤ last := by
        change j.val ≤ n - 1
        omega
      have hpj : p last ≤ p j := hanti hj
      have h1 : 1 - p j ≤ 1 - p last := by linarith
      have hpos : 0 < 1 - p j := by linarith [(hp j).2]
      linarith [Real.log_le_log hpos h1]
    have hnsum : (n : ℝ) * (-Real.log (1 - p last)) ≤ 2 * α * T := by
      calc (n : ℝ) * (-Real.log (1 - p last))
          = ∑ _j : Fin n, (-Real.log (1 - p last)) := by simp
        _ ≤ ∑ j : Fin n, (-Real.log (1 - p j)) := Finset.sum_le_sum (fun j _ => hle_all j)
        _ ≤ 2 * α * T := hsum
    have hlog : -(2 * α * T / (n : ℝ)) ≤ Real.log (1 - p last) := by
      have : -Real.log (1 - p last) ≤ 2 * α * T / (n : ℝ) :=
        (le_div_iff₀ hn_pos).mpr (by linarith)
      linarith
    have hexp : Real.exp (-(2 * α * T / (n : ℝ))) ≤ 1 - p last := by
      have hpos : 0 < 1 - p last := by linarith [(hp last).2]
      calc Real.exp (-(2 * α * T / (n : ℝ)))
          ≤ Real.exp (Real.log (1 - p last)) := Real.exp_le_exp.mpr hlog
        _ = 1 - p last := Real.exp_log hpos
    linarith
  · intro η hη
    dsimp only
    set p₀ := max 0 (1 - Real.exp (-(2 * α * T / (n : ℝ))) - η)
    have hexp_pos : 0 < Real.exp (-(2 * α * T / (n : ℝ))) := Real.exp_pos _
    have hexp_lt : Real.exp (-(2 * α * T / (n : ℝ))) < 1 :=
      Real.exp_lt_one_iff.mpr (by rw [neg_lt_zero]; positivity)
    have hp₀_nonneg : 0 ≤ p₀ := le_max_left _ _
    have hp₀_lt1 : p₀ < 1 := max_lt zero_lt_one (by linarith)
    refine ⟨hp₀_nonneg, hp₀_lt1, ?_⟩
    have h1p₀_gt : Real.exp (-(2 * α * T / (n : ℝ))) < 1 - p₀ := by
      have : p₀ < 1 - Real.exp (-(2 * α * T / (n : ℝ))) := max_lt (by linarith) (by linarith)
      linarith
    have hlog : -(2 * α * T / (n : ℝ)) < Real.log (1 - p₀) := by
      have := Real.log_lt_log hexp_pos h1p₀_gt
      rwa [Real.log_exp] at this
    have : -Real.log (1 - p₀) < 2 * α * T / (n : ℝ) := by linarith
    have hmul := (lt_div_iff₀ hn_pos).mp this
    linarith

public theorem t06_switched_transformer_energy_and_converse :
    (∀ (α T : ℝ) (κ f x z dz : ℝ → ℝ),
      0 < α → 0 < T →
      ContinuousOn κ (Set.Icc 0 T) → ContinuousOn f (Set.Icc 0 T) →
      ContinuousOn x (Set.Icc 0 T) → ContinuousOn z (Set.Icc 0 T) →
      ContinuousOn dz (Set.Icc 0 T) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ κ t ∧ HasDerivAt z (dz t) t ∧
        dz t = -(α + κ t) * z t + Real.sqrt (2 * κ t) * f t + Real.sqrt (2 * α) * x t) →
      let b := fun t => -f t + Real.sqrt (2 * κ t) * z t
      let y := fun t => -x t + Real.sqrt (2 * α) * z t
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt (fun s => z s ^ 2) (f t ^ 2 + x t ^ 2 - b t ^ 2 - y t ^ 2) t) ∧
      (z 0 = 0 → ∀ t ∈ Set.Icc (0 : ℝ) T,
        z t ^ 2 + ∫ u in (0 : ℝ)..t, (b u ^ 2 + y u ^ 2) =
          ∫ u in (0 : ℝ)..t, (f u ^ 2 + x u ^ 2) ∧
        (f = 0 → (x t + y t) ^ 2 / (2 * α) ≤ ∫ u in (0 : ℝ)..t, (x u ^ 2 - y u ^ 2)))) ∧
    (∀ (α T : ℝ) (n : ℕ) (p : Fin n → ℝ),
      0 < α → 0 < T →
      (∀ j : Fin n, 0 < p j ∧ p j < 1) →
      (∑ j : Fin n, -Real.log (1 - p j)) < 2 * α * T →
      let tRel := fun j => -Real.log (1 - p j) / (2 * α)
      (∑ j : Fin n, tRel j) < T ∧
      (∀ j : Fin n,
        ∫ u in (0 : ℝ)..(tRel j), (Real.sqrt (2 * α) * Real.exp (-(α * u))) ^ 2 = p j) ∧
      (∀ K ε : ℝ, 0 < K → 0 < ε →
        ∫ u in (0 : ℝ)..ε,
          (Real.sqrt (2 * K) * Real.exp (-((K + α) * (ε - u)))) ^ 2 =
            (K / (K + α)) * (1 - Real.exp (-(2 * (K + α) * ε)))) ∧
      Filter.Tendsto
        (fun ε : ℝ =>
          (ε ^ (-2 : ℤ) / (ε ^ (-2 : ℤ) + α)) *
            (1 - Real.exp (-(2 * (ε ^ (-2 : ℤ) + α) * ε))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Filter.Tendsto
        (fun ε : ℝ =>
          2 * α * (n : ℝ) * ε +
            Real.exp (-(2 * (ε ^ (-2 : ℤ) + α) * ε)) * (∑ j : Fin n, p j))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (∀ (α T : ℝ) (n : ℕ) (hn : 0 < n), 0 < α → 0 < T →
      (∀ (p : Fin n → ℝ), Antitone p → (∀ j, 0 ≤ p j ∧ p j < 1) →
        (∑ j : Fin n, -Real.log (1 - p j)) ≤ 2 * α * T →
        p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ 1 - Real.exp (-(2 * α * T / (n : ℝ)))) ∧
      (∀ η : ℝ, 0 < η →
        let p₀ := max 0 (1 - Real.exp (-(2 * α * T / (n : ℝ))) - η)
        0 ≤ p₀ ∧ p₀ < 1 ∧ (n : ℝ) * (-Real.log (1 - p₀)) < 2 * α * T)) :=
  ⟨switched_transformer_balance, slot_kernels_and_limits, n_mode_supremum⟩

end CausalLimits
