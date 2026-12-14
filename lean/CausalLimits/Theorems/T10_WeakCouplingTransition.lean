-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CausalLimits.Core.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace CausalLimits

/-!
# Proof of T10 — Weak-Coupling Impedance-Mismatch Phase Transition and Prüfer Trapping Barrier
-/

private lemma t10_pruferQuad_vertex (α K p w : ℝ) (hα : 0 < α) :
    pruferQuad α K p w =
      α * (w - (α + K) / (2 * α)) ^ 2 + (K / p - (α + K) ^ 2 / (4 * α)) := by
  unfold pruferQuad
  field_simp [ne_of_gt hα]
  ring

private lemma t10_strong_coupling_pos (α K p w : ℝ)
    (hα : 0 < α) (hK : α ≤ K) (hp0 : 0 < p) (hp1 : p < 1) (hw : w ≤ 1 / p) :
    0 < pruferQuad α K p w := by
  rw [t10_pruferQuad_vertex α K p w hα]
  by_cases hv : 0 < K / p - (α + K) ^ 2 / (4 * α)
  · have hsq : 0 ≤ α * (w - (α + K) / (2 * α)) ^ 2 := by positivity
    linarith only [hv, hsq]
  · push Not at hv
    have hKpos : 0 < K := lt_of_lt_of_le hα hK
    have h4α : 0 < 4 * α := by linarith
    have h4αK : 0 < 4 * α * K := by positivity
    have h1p_le : 1 / p ≤ (α + K) ^ 2 / (4 * α * K) := by
      rw [div_le_div_iff₀ hp0 h4αK]
      have hmul : K / p ≤ (α + K) ^ 2 / (4 * α) := by linarith only [hv]
      rw [div_le_div_iff₀ hp0 h4α] at hmul
      nlinarith only [hmul]
    have hfrac_le : (α + K) ^ 2 / (4 * α * K) ≤ (α + K) / (2 * α) := by
      rw [div_le_div_iff₀ h4αK (by linarith : 0 < 2 * α)]
      have h2K : α + K ≤ 2 * K := by linarith only [hK]
      have hpos : 0 ≤ 2 * α * (α + K) := by positivity
      nlinarith only [h2K, hpos]
    have h1p_vert : 1 / p ≤ (α + K) / (2 * α) := le_trans h1p_le hfrac_le
    have hsq_ge : (1 / p - (α + K) / (2 * α)) ^ 2 ≤ (w - (α + K) / (2 * α)) ^ 2 := by
      nlinarith only [hw, h1p_vert]
    have hquad_ge : pruferQuad α K p (1 / p) ≤ pruferQuad α K p w := by
      rw [t10_pruferQuad_vertex α K p (1 / p) hα, t10_pruferQuad_vertex α K p w hα]
      nlinarith only [hα, hsq_ge]
    have hval_1p : pruferQuad α K p (1 / p) = α * (1 - p) / p ^ 2 := by
      unfold pruferQuad
      field_simp [ne_of_gt hp0]
      ring
    have hpos_1p : 0 < pruferQuad α K p (1 / p) := by
      rw [hval_1p]
      have h1mp : 0 < 1 - p := by linarith only [hp1]
      positivity
    rw [← t10_pruferQuad_vertex α K p w hα]
    linarith only [hpos_1p, hquad_ge]

private lemma t10_weak_coupling_root (α K p : ℝ)
    (hK0 : 0 < K) (hKα : K < α)
    (hpMis : 4 * α * K / (α + K) ^ 2 ≤ p) (hp1 : p < 1) :
    (α + K) / (2 * α) < 1 / p ∧
    ∃ w_star : ℝ, w_star ∈ Set.Ioc 0 ((α + K) / (2 * α)) ∧
      pruferQuad α K p w_star = 0 := by
  have hα : 0 < α := lt_trans hK0 hKα
  have hp0 : 0 < p := by
    have hpos : 0 < 4 * α * K / (α + K) ^ 2 := by positivity
    linarith only [hpos, hpMis]
  have hvert_lt : (α + K) / (2 * α) < 1 / p := by
    rw [div_lt_div_iff₀ (by linarith : 0 < 2 * α) hp0]
    have h1 : (α + K) * p < 2 * α * p := by nlinarith only [hKα, hp0]
    have h2 : 2 * α * p < 2 * α := by nlinarith only [hα, hp1]
    linarith only [h1, h2]
  have hΔ_nn : 0 ≤ (α + K) ^ 2 - 4 * α * K / p := by
    have h1 : 4 * α * K ≤ p * (α + K) ^ 2 := by
      rwa [div_le_iff₀ (by positivity : 0 < (α + K) ^ 2)] at hpMis
    have h2 : 4 * α * K / p ≤ (α + K) ^ 2 := by
      rw [div_le_iff₀ hp0]; linarith only [h1]
    linarith only [h2]
  set Δ : ℝ := (α + K) ^ 2 - 4 * α * K / p
  set w_star : ℝ := ((α + K) - Real.sqrt Δ) / (2 * α)
  have hsqrt_lt : Real.sqrt Δ < α + K := by
    have hΔ_lt : Δ < (α + K) ^ 2 := by
      dsimp only [Δ]
      have : 0 < 4 * α * K / p := by positivity
      linarith only [this]
    calc Real.sqrt Δ < Real.sqrt ((α + K) ^ 2) := Real.sqrt_lt_sqrt hΔ_nn hΔ_lt
      _ = α + K := Real.sqrt_sq (by linarith only [hα, hK0])
  have hw_pos : 0 < w_star := div_pos (by linarith only [hsqrt_lt]) (by linarith only [hα])
  have hw_le : w_star ≤ (α + K) / (2 * α) := by
    dsimp only [w_star]
    have hs : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg _
    rw [div_le_div_iff_of_pos_right (by linarith only [hα] : 0 < 2 * α)]
    linarith only [hs]
  have hw_root : pruferQuad α K p w_star = 0 := by
    rw [t10_pruferQuad_vertex α K p w_star hα]
    have hdiff : w_star - (α + K) / (2 * α) = -Real.sqrt Δ / (2 * α) := by
      dsimp only [w_star]; ring
    rw [hdiff, neg_div, neg_sq, div_pow, Real.sq_sqrt hΔ_nn]
    dsimp only [Δ]
    field_simp [ne_of_gt hα, ne_of_gt hp0]
    ring
  exact ⟨hvert_lt, w_star, ⟨hw_pos, hw_le⟩, hw_root⟩

private lemma t10_abs_sin_sub (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.sin) (f' := Real.cos) (s := Set.univ) (C := 1)
    (fun z _ => (Real.hasDerivAt_sin z).hasDerivWithinAt)
    (fun z _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

private lemma t10_abs_cos_sub (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.cos) (f' := fun z => -Real.sin z) (s := Set.univ) (C := 1)
    (fun z _ => (Real.hasDerivAt_cos z).hasDerivWithinAt)
    (fun z _ => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

private lemma t10_prufer_lipschitz (α K lam : ℝ) (hα : 0 < α) (hK : 0 < K) (hlam : 0 < lam) :
    let F : ℝ → ℝ := fun θ =>
      2 * α * Real.sin θ ^ 2 - 2 * (α + K) * Real.sin θ * Real.cos θ +
        2 * K * lam * Real.cos θ ^ 2
    let L : ℝ := 4 * α + 2 * (α + K) + 4 * K * lam
    ∀ x y : ℝ, |F x - F y| ≤ L * |x - y| := by
  intro F L x y
  have hsin : |Real.sin x - Real.sin y| ≤ |x - y| := t10_abs_sin_sub x y
  have hcos : |Real.cos x - Real.cos y| ≤ |x - y| := t10_abs_cos_sub x y
  have hsin_sq : |Real.sin x ^ 2 - Real.sin y ^ 2| ≤ 2 * |x - y| := by
    have hfac : Real.sin x ^ 2 - Real.sin y ^ 2 = (Real.sin x + Real.sin y) * (Real.sin x - Real.sin y) := by ring
    rw [hfac, abs_mul]
    have hsum : |Real.sin x + Real.sin y| ≤ 2 :=
      le_trans (abs_add_le _ _) (by linarith only [Real.abs_sin_le_one x, Real.abs_sin_le_one y])
    exact le_trans (mul_le_mul hsum hsin (abs_nonneg _) (by norm_num)) (by linarith)
  have hcos_sq : |Real.cos x ^ 2 - Real.cos y ^ 2| ≤ 2 * |x - y| := by
    have hfac : Real.cos x ^ 2 - Real.cos y ^ 2 = (Real.cos x + Real.cos y) * (Real.cos x - Real.cos y) := by ring
    rw [hfac, abs_mul]
    have hsum : |Real.cos x + Real.cos y| ≤ 2 :=
      le_trans (abs_add_le _ _) (by linarith only [Real.abs_cos_le_one x, Real.abs_cos_le_one y])
    exact le_trans (mul_le_mul hsum hcos (abs_nonneg _) (by norm_num)) (by linarith)
  have hsc : |Real.sin x * Real.cos x - Real.sin y * Real.cos y| ≤ |x - y| := by
    have h2 : Real.sin x * Real.cos x - Real.sin y * Real.cos y =
        (Real.sin (2 * x) - Real.sin (2 * y)) / 2 := by
      rw [Real.sin_two_mul, Real.sin_two_mul]; ring
    rw [h2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlip : |Real.sin (2 * x) - Real.sin (2 * y)| ≤ |2 * x - 2 * y| := t10_abs_sin_sub (2 * x) (2 * y)
    have h2xy : |2 * x - 2 * y| = 2 * |x - y| := by
      rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hlip, h2xy]
  have hF : F x - F y =
      2 * α * (Real.sin x ^ 2 - Real.sin y ^ 2) -
      2 * (α + K) * (Real.sin x * Real.cos x - Real.sin y * Real.cos y) +
      2 * K * lam * (Real.cos x ^ 2 - Real.cos y ^ 2) := by
    dsimp only [F]; ring
  rw [hF]
  have htri1 : |2 * α * (Real.sin x ^ 2 - Real.sin y ^ 2) -
        2 * (α + K) * (Real.sin x * Real.cos x - Real.sin y * Real.cos y) +
        2 * K * lam * (Real.cos x ^ 2 - Real.cos y ^ 2)| ≤
      |2 * α * (Real.sin x ^ 2 - Real.sin y ^ 2)| +
        |2 * (α + K) * (Real.sin x * Real.cos x - Real.sin y * Real.cos y)| +
        |2 * K * lam * (Real.cos x ^ 2 - Real.cos y ^ 2)| := by
    calc _ ≤ |2 * α * (Real.sin x ^ 2 - Real.sin y ^ 2) -
              2 * (α + K) * (Real.sin x * Real.cos x - Real.sin y * Real.cos y)| +
              |2 * K * lam * (Real.cos x ^ 2 - Real.cos y ^ 2)| := abs_add_le _ _
      _ ≤ _ := add_le_add (abs_sub _ _) le_rfl
  rw [abs_mul (2 * α), abs_mul (2 * (α + K)), abs_mul (2 * K * lam),
    abs_of_pos (by linarith only [hα] : 0 < 2 * α),
    abs_of_pos (by linarith only [hα, hK] : 0 < 2 * (α + K)),
    abs_of_pos (by positivity : 0 < 2 * K * lam)] at htri1
  have h1 := mul_le_mul_of_nonneg_left hsin_sq (by linarith only [hα] : 0 ≤ 2 * α)
  have h2 := mul_le_mul_of_nonneg_left hsc (by linarith only [hα, hK] : 0 ≤ 2 * (α + K))
  have h3 := mul_le_mul_of_nonneg_left hcos_sq (by positivity : 0 ≤ 2 * K * lam)
  dsimp only [L]
  linarith only [htri1, h1, h2, h3]

theorem t10_weak_coupling_phase_transition_and_trapping_barrier :
    (∀ (α K p w : ℝ), 0 < α →
      pruferQuad α K p w =
        α * (w - (α + K) / (2 * α)) ^ 2 + (K / p - (α + K) ^ 2 / (4 * α))) ∧
    (∀ (α K p w : ℝ), 0 < α → α ≤ K → 0 < p → p < 1 → w ≤ 1 / p →
      0 < pruferQuad α K p w) ∧
    (∀ (α K : ℝ), 0 < K → K < α →
      let pMis := 4 * α * K / (α + K) ^ 2
      pMis = 1 - ((α - K) / (α + K)) ^ 2 ∧
      0 < pMis ∧ pMis < 1 ∧
      (∀ p w : ℝ, 0 < p → p < pMis → 0 < pruferQuad α K p w) ∧
      (∀ p : ℝ, pMis ≤ p → p < 1 →
        (α + K) / (2 * α) < 1 / p ∧
        ∃ w_star : ℝ, w_star ∈ Set.Ioc 0 ((α + K) / (2 * α)) ∧
          pruferQuad α K p w_star = 0)) ∧
    (∀ (α K p T : ℝ) (θ dθ κ : ℝ → ℝ),
      0 < K → K < α → 0 < T →
      4 * α * K / (α + K) ^ 2 ≤ p → p < 1 →
      θ 0 = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ κ t ∧ κ t ≤ K) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt θ (dθ t) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        dθ t ≤ 2 * α * Real.sin (θ t) ^ 2 -
          2 * (α + κ t) * Real.sin (θ t) * Real.cos (θ t) +
          2 * κ t * (1 / p) * Real.cos (θ t) ^ 2) →
      ∃ w_star : ℝ, 0 < w_star ∧ pruferQuad α K p w_star = 0 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, θ t < Real.arctan w_star ∧ θ t < Real.pi / 2) := by
  refine ⟨t10_pruferQuad_vertex, t10_strong_coupling_pos, ?_, ?_⟩
  · intro α K hK0 hKα
    have hα : 0 < α := lt_trans hK0 hKα
    have hsum_pos : 0 < α + K := by linarith only [hα, hK0]
    dsimp only
    have hpMis_eq : 4 * α * K / (α + K) ^ 2 = 1 - ((α - K) / (α + K)) ^ 2 := by
      field_simp [ne_of_gt hsum_pos]; ring
    have hpMis_pos : 0 < 4 * α * K / (α + K) ^ 2 := by positivity
    have hpMis_lt1 : 4 * α * K / (α + K) ^ 2 < 1 := by
      rw [hpMis_eq]
      have hsq : 0 < ((α - K) / (α + K)) ^ 2 := sq_pos_of_pos (div_pos (by linarith) hsum_pos)
      linarith only [hsq]
    refine ⟨hpMis_eq, hpMis_pos, hpMis_lt1, ?_, fun p hp1 hp2 =>
      t10_weak_coupling_root α K p hK0 hKα hp1 hp2⟩
    intro p w hp0 hp_lt
    rw [t10_pruferQuad_vertex α K p w hα]
    have h1 : p * (α + K) ^ 2 < 4 * α * K := by
      rwa [lt_div_iff₀ (by positivity : 0 < (α + K) ^ 2)] at hp_lt
    have hv : 0 < K / p - (α + K) ^ 2 / (4 * α) := by
      rw [sub_pos, div_lt_div_iff₀ (by linarith : 0 < 4 * α) hp0]
      linarith only [h1]
    have hsq : 0 ≤ α * (w - (α + K) / (2 * α)) ^ 2 := by positivity
    linarith only [hv, hsq]
  · intro α K p T θ dθ κ hK0 hKα hT hpMis hp1 hθ0 hκ hderiv hdθ
    have hα : 0 < α := lt_trans hK0 hKα
    have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hpMis
    obtain ⟨hvert_lt, w_star, ⟨hw_pos, hw_le⟩, hw_root⟩ :=
      t10_weak_coupling_root α K p hK0 hKα hpMis hp1
    have hw_lt_1p : w_star < 1 / p := lt_of_le_of_lt hw_le hvert_lt
    set θs : ℝ := Real.arctan w_star
    have hθs_pos : 0 < θs := by
      dsimp only [θs]; rw [← Real.arctan_zero]; exact Real.arctan_strictMono hw_pos
    have hθs_lt_pi2 : θs < Real.pi / 2 := Real.arctan_lt_pi_div_two w_star
    refine ⟨w_star, hw_pos, hw_root, ?_⟩
    have hlt : ∀ t ∈ Set.Icc (0 : ℝ) T, θ t < θs := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨t_bad, ht_bad_mem, hθ_bad⟩
      have hθ_cont : ContinuousOn θ (Set.Icc 0 T) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) T | θs ≤ θ t}
      have hSne : S.Nonempty := ⟨t_bad, ht_bad_mem, hθ_bad⟩
      have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
      have hSclosed : IsClosed S := hθ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      set t₁ : ℝ := sInf S
      have ht₁_mem : t₁ ∈ S := hSclosed.csInf_mem hSne hSbdd
      have ht₁_pos : 0 < t₁ := by
        by_contra h0
        have ht₁0 : t₁ = 0 := le_antisymm (not_lt.mp h0) ht₁_mem.1.1
        have := ht₁_mem.2
        rw [ht₁0, hθ0] at this
        linarith only [hθs_pos, this]
      have hlt_before : ∀ t ∈ Set.Ico (0 : ℝ) t₁, θ t < θs := by
        intro t ht
        by_contra hge
        push Not at hge
        have htS : t ∈ S := ⟨⟨ht.1, le_trans (le_of_lt ht.2) ht₁_mem.1.2⟩, hge⟩
        exact not_le_of_gt ht.2 (csInf_le hSbdd htS)
      have hθt₁ : θ t₁ = θs := by
        apply le_antisymm _ ht₁_mem.2
        by_contra hgt
        push Not at hgt
        have hcont1 : ContinuousWithinAt θ (Set.Icc 0 T) t₁ := hθ_cont t₁ ht₁_mem.1
        rcases (Metric.continuousWithinAt_iff.mp hcont1) (θ t₁ - θs) (sub_pos.mpr hgt) with
          ⟨δ, hδ, hball⟩
        let t' : ℝ := max 0 (t₁ - δ / 2)
        have ht'_lt : t' < t₁ := max_lt ht₁_pos (by linarith)
        have ht'_mem : t' ∈ Set.Icc 0 T := ⟨le_max_left _ _, le_trans (le_of_lt ht'_lt) ht₁_mem.1.2⟩
        have ht'_dist : dist t' t₁ < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt)]
          have : t₁ - δ / 2 ≤ t' := le_max_right _ _
          linarith only [this, hδ]
        have h1 : |θ t' - θ t₁| < θ t₁ - θs := by
          simpa [Real.dist_eq] using hball ht'_mem ht'_dist
        have h2 := hlt_before t' ⟨le_max_left _ _, ht'_lt⟩
        have h3 := (abs_lt.mp h1).1
        linarith only [h2, h3]
      -- Pick t₀ = sup {t ∈ [0, t₁] | θ t ≤ 0} so 0 ≤ θ t ≤ θs on [t₀, t₁]
      let R : Set ℝ := {t ∈ Set.Icc (0 : ℝ) t₁ | θ t ≤ 0}
      have hRne : R.Nonempty := ⟨0, ⟨le_rfl, le_of_lt ht₁_pos⟩, by rw [hθ0]⟩
      have hRbdd : BddAbove R := ⟨t₁, fun t ht => ht.1.2⟩
      have hRcont : ContinuousOn θ (Set.Icc 0 t₁) :=
        hθ_cont.mono (Set.Icc_subset_Icc_right ht₁_mem.1.2)
      have hRclosed : IsClosed R := hRcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      set t₀ : ℝ := sSup R
      have ht₀_mem : t₀ ∈ R := hRclosed.csSup_mem hRne hRbdd
      have ht₀_lt : t₀ < t₁ := by
        apply lt_of_le_of_ne ht₀_mem.1.2
        intro heq
        have := ht₀_mem.2
        rw [heq, hθt₁] at this
        linarith only [hθs_pos, this]
      have hθ_range : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ θ t ∧ θ t ≤ θs := by
        intro t ht
        refine ⟨?_, ?_⟩
        · by_cases htt0 : t = t₀
          · subst htt0
            by_contra hneg
            push Not at hneg
            have hcont0 : ContinuousWithinAt θ (Set.Icc 0 t₁) t₀ := hRcont t₀ ht₀_mem.1
            rcases (Metric.continuousWithinAt_iff.mp hcont0) (-θ t₀) (by linarith only [hneg]) with
              ⟨δ, hδ, hball⟩
            let s' : ℝ := min t₁ (t₀ + δ / 2)
            have hs'_gt : t₀ < s' := lt_min ht₀_lt (by linarith)
            have hs'_mem : s' ∈ Set.Icc 0 t₁ := ⟨le_trans ht₀_mem.1.1 (le_of_lt hs'_gt), min_le_left _ _⟩
            have hs'_dist : dist s' t₀ < δ := by
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]
              have : s' ≤ t₀ + δ / 2 := min_le_right _ _
              linarith only [this, hδ]
            have h1 : |θ s' - θ t₀| < -θ t₀ := by
              simpa [Real.dist_eq] using hball hs'_mem hs'_dist
            have hs'_lt0 : θ s' < 0 := by linarith only [(abs_lt.mp h1).2]
            have hs'_R : s' ∈ R := ⟨hs'_mem, le_of_lt hs'_lt0⟩
            exact not_le_of_gt hs'_gt (le_csSup hRbdd hs'_R)
          · have ht_gt : t₀ < t := lt_of_le_of_ne ht.1 (Ne.symm htt0)
            by_contra hneg
            push Not at hneg
            have htR : t ∈ R := ⟨⟨le_trans ht₀_mem.1.1 ht.1, ht.2⟩, le_of_lt hneg⟩
            exact not_le_of_gt ht_gt (le_csSup hRbdd htR)
        · by_cases htt1 : t = t₁
          · rw [htt1, hθt₁]
          · exact le_of_lt (hlt_before t ⟨le_trans ht₀_mem.1.1 ht.1, lt_of_le_of_ne ht.2 htt1⟩)
      have hθt₀ : θ t₀ = 0 := le_antisymm ht₀_mem.2 (hθ_range t₀ ⟨le_rfl, le_of_lt ht₀_lt⟩).1
      -- Gronwall comparison with F_K on [t₀, t₁]
      let F : ℝ → ℝ := fun u =>
        2 * α * Real.sin u ^ 2 - 2 * (α + K) * Real.sin u * Real.cos u +
          2 * K * (1 / p) * Real.cos u ^ 2
      let L : ℝ := 4 * α + 2 * (α + K) + 4 * K * (1 / p)
      have hF_θs : F θs = 0 := by
        dsimp only [F, θs]
        have hcos_ne : Real.cos (Real.arctan w_star) ≠ 0 :=
          ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨lt_trans (by linarith only [Real.pi_pos]) hθs_pos, hθs_lt_pi2⟩)
        have hsin_eq : Real.sin (Real.arctan w_star) = w_star * Real.cos (Real.arctan w_star) := by
          have := Real.tan_arctan w_star
          rw [Real.tan_eq_sin_div_cos, div_eq_iff hcos_ne] at this
          exact this
        rw [hsin_eq]
        have hfac : 2 * α * (w_star * Real.cos (Real.arctan w_star)) ^ 2 -
              2 * (α + K) * (w_star * Real.cos (Real.arctan w_star)) * Real.cos (Real.arctan w_star) +
              2 * K * (1 / p) * Real.cos (Real.arctan w_star) ^ 2 =
            2 * Real.cos (Real.arctan w_star) ^ 2 * pruferQuad α K p w_star := by
          unfold pruferQuad; ring
        rw [hfac, hw_root, mul_zero]
      have hdθ_le_L : ∀ t ∈ Set.Icc t₀ t₁, dθ t ≤ L * (θs - θ t) := by
        intro t ht
        have htT : t ∈ Set.Icc 0 T := ⟨le_trans ht₀_mem.1.1 ht.1, le_trans ht.2 ht₁_mem.1.2⟩
        have ⟨h0le, hleθs⟩ := hθ_range t ht
        have hcos_pos : 0 < Real.cos (θ t) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos, h0le], lt_of_le_of_lt hleθs hθs_lt_pi2⟩
        have htan_le : Real.tan (θ t) ≤ w_star := by
          rw [← Real.tan_arctan w_star]
          exact Real.strictMonoOn_tan.monotoneOn
            ⟨by linarith only [Real.pi_pos, h0le], lt_of_le_of_lt hleθs hθs_lt_pi2⟩
            ⟨by linarith only [Real.pi_pos, hθs_pos], hθs_lt_pi2⟩ hleθs
        have hcoeff_nn : 0 ≤ 2 * Real.cos (θ t) ^ 2 * (1 / p - Real.tan (θ t)) := by
          have : 0 ≤ 1 / p - Real.tan (θ t) := by linarith only [htan_le, hw_lt_1p]
          positivity
        have hsin_eq : Real.sin (θ t) = Real.tan (θ t) * Real.cos (θ t) := by
          rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ (ne_of_gt hcos_pos)]
        have hle_F : dθ t ≤ F (θ t) := by
          have h1 := hdθ t htT
          have h2 : (2 * α * Real.sin (θ t) ^ 2 - 2 * (α + κ t) * Real.sin (θ t) * Real.cos (θ t) +
              2 * κ t * (1 / p) * Real.cos (θ t) ^ 2) =
              F (θ t) - (K - κ t) * (2 * Real.cos (θ t) ^ 2 * (1 / p - Real.tan (θ t))) := by
            dsimp only [F]; rw [hsin_eq]; ring
          rw [h2] at h1
          have hsub : 0 ≤ (K - κ t) * (2 * Real.cos (θ t) ^ 2 * (1 / p - Real.tan (θ t))) :=
            mul_nonneg (by linarith only [(hκ t htT).2]) hcoeff_nn
          linarith only [h1, hsub]
        have hlip : |F (θ t) - F θs| ≤ L * |θ t - θs| :=
          t10_prufer_lipschitz α K (1 / p) hα hK0 (by positivity) (θ t) θs
        rw [hF_θs, sub_zero, abs_of_nonpos (sub_nonpos.mpr hleθs)] at hlip
        have hF_le : F (θ t) ≤ L * (θs - θ t) := by
          have := (abs_le.mp hlip).2
          linarith only [this]
        linarith only [hle_F, hF_le]
      let ψ : ℝ → ℝ := fun t => Real.exp (L * t) * (θs - θ t)
      have hψ_deriv : ∀ t ∈ Set.Icc t₀ t₁,
          HasDerivAt ψ (Real.exp (L * t) * (L * (θs - θ t) - dθ t)) t := by
        intro t ht
        have htT : t ∈ Set.Icc 0 T := ⟨le_trans ht₀_mem.1.1 ht.1, le_trans ht.2 ht₁_mem.1.2⟩
        have h1 : HasDerivAt (fun s => Real.exp (L * s)) (Real.exp (L * t) * L) t := by
          have hL : HasDerivAt (fun s => L * s) L t := by simpa using (hasDerivAt_id t).const_mul L
          exact hL.exp
        have h2 : HasDerivAt (fun s => θs - θ s) (-dθ t) t := (hderiv t htT).const_sub θs
        convert h1.mul h2 using 1; ring
      have hψ_mono : MonotoneOn ψ (Set.Icc t₀ t₁) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc t₀ t₁)
        · exact fun t ht => (hψ_deriv t ht).continuousAt.continuousWithinAt
        · exact fun t ht => (hψ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [(hψ_deriv t (interior_subset ht)).deriv]
          exact mul_nonneg (le_of_lt (Real.exp_pos _)) (sub_nonneg.mpr (hdθ_le_L t (interior_subset ht)))
      have hle_end := hψ_mono ⟨le_rfl, le_of_lt ht₀_lt⟩ ⟨le_of_lt ht₀_lt, le_rfl⟩ (le_of_lt ht₀_lt)
      dsimp only [ψ] at hle_end
      rw [hθt₀, hθt₁, sub_zero, sub_self, mul_zero] at hle_end
      have hpos_start : 0 < Real.exp (L * t₀) * θs := mul_pos (Real.exp_pos _) hθs_pos
      linarith only [hle_end, hpos_start]
    exact fun t ht => ⟨hlt t ht, lt_trans (hlt t ht) hθs_lt_pi2⟩

end CausalLimits
