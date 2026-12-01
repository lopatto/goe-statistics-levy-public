module

public import Gaussian.GOEShiftVarianceByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The probability measures carried by the semicircle and arcsine densities. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace LevyProbe

private theorem semicircleDensity_zero_outside {x : ℝ} (hx : x ∉ Ioo (-2) 2) :
    semicircleDensity x = 0 := by
  simp only [semicircleDensity_eq_goeArcsineDensity x, goeArcsineDensity,
    goeShiftVarianceEndpoint_zero_outside hx, mul_zero]

theorem integral_semicircleDensity_eq_one : (∫ x, semicircleDensity x) = 1 := by
  have hEq (u : ℝ) : semicircleDensity (2*u) = Real.pi⁻¹ * Real.sqrt (1-u^2) := by
    have hMax : Real.sqrt (max (4-(2*u)^2) 0) = 2 * Real.sqrt (1-u^2) := by
      by_cases hu : 0 ≤ 1-u^2
      · have hmulti : 4-(2*u)^2 = 4 * (1-u^2) := by ring
        rw [hmulti, max_eq_left (mul_nonneg (by norm_num) hu),
          Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
        have h4 : Real.sqrt (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4]
      · have hneg : 4-(2*u)^2 ≤ 0 := by nlinarith only [le_of_not_ge hu]
        rw [max_eq_right hneg, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hu), mul_zero]
    rw [semicircleDensity, hMax]
    field_simp [Real.pi_pos.ne']
  have hScale := intervalIntegral.mul_integral_comp_mul_left
    (f := semicircleDensity) (a := -1) (b := 1) (c := 2)
  have hI : (∫ x in (-2 : ℝ)..2, semicircleDensity x) = 1 := by
    norm_num only [mul_neg, mul_one] at hScale
    rw [← hScale]
    simp_rw [hEq]
    rw [intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
    field_simp [Real.pi_pos.ne']
  rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
    integral_Ioc_eq_integral_Ioo,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => semicircleDensity_zero_outside hx)]
    at hI
  exact hI

/-- The arcsine probability measure carried by the GOE spectral interval. -/
def goeArcsineMeasure : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (goeArcsineDensity x))

/-- The normalized semicircle probability measure in the manuscript's scale. -/
def goeSemicircleMeasure : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (semicircleDensity x))

private theorem withDensity_isProbability_of_integral_eq_one {f : ℝ → ℝ}
    (hI : Integrable f) (h₀ : ∀ x, 0 ≤ f x) (hMass : (∫ x, f x) = 1) :
    IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (f x))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ h₀), hMass, ENNReal.ofReal_one]

instance : IsProbabilityMeasure goeArcsineMeasure :=
  withDensity_isProbability_of_integral_eq_one integrable_goeArcsineDensity
    goeArcsineDensity_nonneg integral_goeArcsineDensity_eq_one

instance : IsProbabilityMeasure goeSemicircleMeasure :=
  withDensity_isProbability_of_integral_eq_one integrable_semicircleDensity
    semicircleDensity_nonneg integral_semicircleDensity_eq_one

private theorem integral_withDensity_ofReal_eq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) (g : ℝ → E) :
    (∫ x, g x ∂(volume.withDensity (fun x => ENNReal.ofReal (f x)))) = ∫ x, f x • g x := by
  rw [show (fun x => ENNReal.ofReal (f x)) = fun x => (Real.toNNReal (f x) : ℝ≥0∞) from rfl,
    integral_withDensity_eq_integral_smul hf.real_toNNReal]
  apply integral_congr_ae
  filter_upwards with x
  change (Real.toNNReal (f x) : ℝ) • g x = f x • g x
  rw [Real.coe_toNNReal _ (h₀ x)]

theorem integral_goeArcsineMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    (∫ x, g x ∂goeArcsineMeasure) = ∫ x, goeArcsineDensity x • g x :=
  integral_withDensity_ofReal_eq_smul measurable_goeArcsineDensity goeArcsineDensity_nonneg g

theorem integral_goeSemicircleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    (∫ x, g x ∂goeSemicircleMeasure) = ∫ x, semicircleDensity x • g x :=
  integral_withDensity_ofReal_eq_smul continuous_semicircleDensity.measurable semicircleDensity_nonneg g

theorem goeSemicircleMeasure_real_apply {s : Set ℝ} (hs : MeasurableSet s) :
    goeSemicircleMeasure.real s = ∫ x in s, semicircleDensity x := by
  rw [Measure.real_def, goeSemicircleMeasure, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal integrable_semicircleDensity.integrableOn
      (ae_of_all _ semicircleDensity_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg semicircleDensity_nonneg)]

theorem goeSemicircleMeasure_real_Iio (x : ℝ) :
    goeSemicircleMeasure.real (Iio x) = ∫ y in Iio x, semicircleDensity y :=
  goeSemicircleMeasure_real_apply measurableSet_Iio

theorem goeSemicircleMeasure_real_Iic (x : ℝ) :
    goeSemicircleMeasure.real (Iic x) = ∫ y in Iio x, semicircleDensity y := by
  rw [goeSemicircleMeasure_real_apply measurableSet_Iic, integral_Iic_eq_integral_Iio]

theorem goeSemicircleMeasure_singleton (x : ℝ) : goeSemicircleMeasure {x} = 0 := by
  rw [goeSemicircleMeasure, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure]

end LevyProbe
