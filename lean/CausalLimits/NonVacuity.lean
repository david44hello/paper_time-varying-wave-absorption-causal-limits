-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CausalLimits.Core.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace CausalLimits

open MeasureTheory Set

/-- Concrete non-vacuity witness for `FullWavelengthPulseData δ` for every `0 < δ ≤ 10⁻⁴`,
constructed with empty transition strips and unit modulus outside `(δ, 2 δ)`. -/
public noncomputable def nv_fullWavelengthPulseData
    (δ : ℝ) (hδ : 0 < δ) (_hδ_le : δ ≤ 1 / 10000) : FullWavelengthPulseData δ where
  gammaEff := fun φ u =>
    if δ < u ∧ u < 2 * δ then
      ((1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u) : ℝ) : ℂ)
    else 1
  strips := ∅
  strips_measurable := MeasurableSet.empty
  strips_subset := empty_subset _
  strips_measure := by simp
  gamma_ne_zero := by
    intro φ u _
    by_cases h : δ < u ∧ u < 2 * δ
    · simp only [h, and_self, ↓reduceIte]
      have hcos : -1 ≤ Real.cos (φ + filledBandBeta δ u) := Real.neg_one_le_cos _
      have hpos : (0 : ℝ) < 1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u) := by linarith
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
    · simp [h]
  gamma_integrable := by
    intro φ
    have hmeas_beta : Measurable (filledBandBeta δ) := by
      unfold filledBandBeta
      refine Measurable.mul_const ?_ _
      have hfloor : Measurable (Int.floor : ℝ → ℤ) := Int.floor_mono.measurable
      exact (measurable_from_top.comp (hfloor.comp
        (measurable_const.mul (measurable_const.sub (measurable_const.div measurable_id)))))
    have hmeas_g : Measurable (fun u =>
        if δ < u ∧ u < 2 * δ then
          ((1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u) : ℝ) : ℂ)
        else 1) := by
      refine Measurable.ite (measurableSet_Ioo) ?_ measurable_const
      exact Complex.continuous_ofReal.measurable.comp
        (measurable_const.add (measurable_const.mul
          (Real.continuous_cos.measurable.comp (measurable_const.add hmeas_beta))))
    have hmeas : Measurable (fun u : ℝ =>
        Real.log (1 / ‖if δ < u ∧ u < 2 * δ then
          ((1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u) : ℝ) : ℂ) else 1‖) / u ^ 2) :=
      ((Real.measurable_log.comp (measurable_const.div hmeas_g.norm)).div (measurable_id.pow_const 2))
    have hfin_Ioo : volume (Set.Ioo δ (2 * δ)) < ⊤ := by simp [Real.volume_Ioo]
    have hdom : IntegrableOn (Set.indicator (Set.Ioo δ (2 * δ)) (fun _ => Real.log 5 / δ ^ 2))
        (Set.Ioi 0) :=
      ((integrableOn_const hfin_Ioo.ne).integrable_indicator measurableSet_Ioo).integrableOn
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    by_cases h : δ < u ∧ u < 2 * δ
    · have hu_mem : u ∈ Set.Ioo δ (2 * δ) := h
      simp only [h, and_self, ↓reduceIte, Set.indicator_of_mem hu_mem]
      have hcos_lo : -1 ≤ Real.cos (φ + filledBandBeta δ u) := Real.neg_one_le_cos _
      have hcos_hi : Real.cos (φ + filledBandBeta δ u) ≤ 1 := Real.cos_le_one _
      have hval_lo : (1 / 5 : ℝ) ≤ 1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u) := by
        linarith
      have hval_hi : 1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u) ≤ 9 / 5 := by
        linarith
      have hval_pos : 0 < 1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u) := by linarith
      rw [Complex.norm_real, Real.norm_of_nonneg hval_pos.le, Real.norm_eq_abs,
        abs_div, abs_of_pos (sq_pos_of_pos hu)]
      have hlog_le : |Real.log (1 / (1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)))| ≤
          Real.log 5 := by
        rw [abs_le]
        constructor
        · have h1 : (5 / 9 : ℝ) ≤ 1 / (1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)) := by
            rw [div_le_div_iff₀ (by norm_num) hval_pos]; linarith
          have h2 : (1 / 5 : ℝ) ≤ 5 / 9 := by norm_num
          calc -Real.log 5 = Real.log (1 / 5) := by rw [one_div, Real.log_inv]
            _ ≤ Real.log (1 / (1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u))) :=
              Real.log_le_log (by norm_num) (le_trans h2 h1)
        · have h1 : 1 / (1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)) ≤ 5 := by
            rw [div_le_iff₀ hval_pos]; linarith
          exact Real.log_le_log (one_div_pos.mpr hval_pos) h1
      have hlog5_nonneg : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
      have hu2 : δ ^ 2 ≤ u ^ 2 := sq_le_sq' (by linarith) h.1.le
      calc |Real.log (1 / (1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)))| / u ^ 2
          ≤ Real.log 5 / u ^ 2 := div_le_div_of_nonneg_right hlog_le (sq_nonneg u)
        _ ≤ Real.log 5 / δ ^ 2 := div_le_div_of_nonneg_left hlog5_nonneg (sq_pos_of_pos hδ) hu2
    · simp [h]
  subband_bound := by
    intro φ u hu
    have hnot : ¬ (δ < u ∧ u < 2 * δ) := fun h => not_lt_of_gt hu.2 h.1
    simp only [hnot, ↓reduceIte, norm_one, Real.log_one]
    positivity
  mainband_outside_strips := by
    intro φ u hu _
    have h : δ < u ∧ u < 2 * δ := hu
    simp only [h, and_self, ↓reduceIte]
    rw [Complex.norm_real, Real.norm_eq_abs, sub_self]
    have hu_pos : 0 < u := lt_trans hδ hu.1
    linarith
  mainband_on_strips := by
    intro _ _ _ h
    exact False.elim h
  midband_bound := by
    intro φ u hu
    have hnot : ¬ (δ < u ∧ u < 2 * δ) := fun h => not_lt_of_gt hu.1 h.2
    simp only [hnot, ↓reduceIte, norm_one, Real.log_one]
    linarith [hu.1]
  highband_bound := by
    intro φ u hu
    have hnot : ¬ (δ < u ∧ u < 2 * δ) := fun h => by linarith [h.2]
    simp only [hnot, ↓reduceIte, norm_one, Real.log_one]
    exact Real.log_nonneg (by norm_num)

end CausalLimits
