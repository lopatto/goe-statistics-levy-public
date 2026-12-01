module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! A common lower expectation bound gives a probability bound for low barrier crossings. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace LevyProbe

/-- The initial localization is a measurable event. The desired crossing set
can be any subset of the paths on which the stopped barrier falls far enough. -/
theorem measure_dysonCluster_lowerCrossing_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (A H : Set Ω) (hA : MeasurableSet A)
    (F₀ F : Ω → ℝ) (hI₀ : Integrable F₀ P) (hI : Integrable F P) {L M q : ℝ} (hq : q < M)
    (hU : ∀ᵐ w ∂P, F w ≤ M) (hL : ∀ᵐ w ∂P, w ∈ A → L ≤ F₀ w)
    (hOut : ∀ᵐ w ∂P, w ∉ A → F w = F₀ w)
    (hLower : (∫ w, F₀ w ∂P) ≤ ∫ w, F w ∂P)
    (hH : ∀ᵐ w ∂P, w ∈ H → w ∈ A ∧ F w ≤ q) :
    P H ≤ ENNReal.ofReal (max 0 (M-L)/(M-q)) := by
  let D₀ := A.indicator (fun w => M-F₀ w)
  let D := A.indicator (fun w => M-F w)
  have hD₀ : Integrable D₀ P := ((integrable_const M).sub hI₀).indicator hA
  have hD : Integrable D P := ((integrable_const M).sub hI).indicator hA
  have hDef : ∀ᵐ w ∂P, D₀ w-D w = F w-F₀ w := by
    filter_upwards [hOut] with w h
    by_cases hw : w ∈ A
    · simp only [D₀,D,indicator_of_mem hw]
      ring
    · simp only [D₀,D,indicator_of_notMem hw,h hw,sub_self]
  have hDefI := integral_congr_ae hDef
  rw [integral_sub hD₀ hD,integral_sub hI hI₀] at hDefI
  have hMean : (∫ w, D w ∂P) ≤ ∫ w, D₀ w ∂P := by linarith only [hDefI,hLower]
  have hUp : (∫ w, D₀ w ∂P) ≤ max 0 (M-L) := by
    have hDom : ∀ᵐ w ∂P, D₀ w ≤ max 0 (M-L) := by
      filter_upwards [hL] with w h
      by_cases hw : w ∈ A
      · rw [show D₀ w = M-F₀ w from indicator_of_mem hw _]
        exact (sub_le_sub_left (h hw) M).trans (le_max_right _ _)
      · rw [show D₀ w = 0 from indicator_of_notMem hw _]
        exact le_max_left _ _
    have hu := integral_mono_ae hD₀ (integrable_const _) hDom
    simpa only [integral_const,probReal_univ,one_smul] using hu
  have hDpos : ∀ᵐ w ∂P, 0 ≤ D w := by
    filter_upwards [hU] with w hw
    by_cases h : w ∈ A
    · rw [show D w = M-F w from indicator_of_mem h _]
      exact sub_nonneg.mpr hw
    · rw [show D w = 0 from indicator_of_notMem h _]
  let c := (M-q)⁻¹
  have hgap : 0 < M-q := sub_pos.mpr hq
  have hc : 0 ≤ c := inv_nonneg.mpr hgap.le
  have hCover : ∀ᵐ w ∂P, w ∈ H → w ∈ {w | 1 ≤ c*D w} := by
    filter_upwards [hH] with w hw hMem
    obtain ⟨hwA,hwQ⟩ := hw hMem
    change 1 ≤ c*D w
    rw [show D w = M-F w from indicator_of_mem hwA _,← inv_mul_cancel₀ hgap.ne']
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hwQ M) hc
  calc
    _ ≤ P {w | 1 ≤ c*D w} := measure_mono_ae hCover
    _ ≤ ENNReal.ofReal (∫ w, c*D w ∂P) := (hD.const_mul c).measure_le_integral
      (hDpos.mono fun _ h => mul_nonneg hc h) (fun _ h => h)
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_const_mul,div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hMean.trans hUp) hc

end LevyProbe
