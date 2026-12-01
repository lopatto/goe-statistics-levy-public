module

public import Gaussian.TruncatedCauchyAnnulus
public import Gaussian.CauchyFourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The symmetric large-jump mark law of the Cauchy generator. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the normalized density of an omitted
Cauchy jump, supported on `cutoff < |x|`. -/
def cauchyTailJumpDensity (cutoff x : ℝ) : ℝ :=
  if cutoff < |x| then (cutoff / 2) * (x^2)⁻¹ else 0

/-- `universalityperturbation2`: the symmetric law of one omitted jump. -/
def cauchyTailJumpMeasure (cutoff : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (cauchyTailJumpDensity cutoff x)

/-- `universalityperturbation2`: the unnormalized positive tail weight. -/
def cauchyRightTailWeight (cutoff : ℝ) : ℝ → ℝ :=
  (Ioi cutoff).indicator cauchyJumpWeight

theorem measurable_cauchyTailJumpDensity (cutoff : ℝ) :
    Measurable (cauchyTailJumpDensity cutoff) := by
  unfold cauchyTailJumpDensity
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) (by fun_prop)

theorem cauchyTailJumpDensity_nonneg {cutoff : ℝ} (hCutoff : 0 ≤ cutoff) (x : ℝ) :
    0 ≤ cauchyTailJumpDensity cutoff x := by
  unfold cauchyTailJumpDensity
  split
  · positivity
  · exact le_rfl

theorem integrableOn_cauchyJumpWeight_Ioi {cutoff : ℝ} (hCutoff : 0 < cutoff) :
    IntegrableOn cauchyJumpWeight (Ioi cutoff) := by
  have h := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hCutoff
  refine h.congr_fun (fun z hz => ?_) measurableSet_Ioi
  change z ^ (-2 : ℝ) = cauchyJumpWeight z
  rw [cauchyJumpWeight, Real.rpow_neg (hCutoff.trans hz).le, Real.rpow_two]

theorem integral_cauchyJumpWeight_Ioi {cutoff : ℝ} (hCutoff : 0 < cutoff) :
    (∫ z in Ioi cutoff, cauchyJumpWeight z) = cutoff⁻¹ := by
  have h := integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hCutoff
  have heq : (∫ z in Ioi cutoff, z ^ (-2 : ℝ)) = ∫ z in Ioi cutoff, cauchyJumpWeight z := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    change z ^ (-2 : ℝ) = cauchyJumpWeight z
    rw [cauchyJumpWeight, Real.rpow_neg (hCutoff.trans hz).le, Real.rpow_two]
  rw [← heq, h, show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  ring

theorem integrable_cauchyRightTailWeight {cutoff : ℝ} (hCutoff : 0 < cutoff) :
    Integrable (cauchyRightTailWeight cutoff) :=
  (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_cauchyJumpWeight_Ioi hCutoff)

theorem cauchyTailJumpDensity_eq_add {cutoff : ℝ} (hCutoff : 0 < cutoff) (x : ℝ) :
    cauchyTailJumpDensity cutoff x =
      cutoff / 2 * (cauchyRightTailWeight cutoff x + cauchyRightTailWeight cutoff (-x)) := by
  rcases le_or_gt 0 x with hx | hx
  · have hn : ¬ cutoff < -x := not_lt.mpr ((neg_nonpos.mpr hx).trans hCutoff.le)
    by_cases h : cutoff < x <;>
      simp [cauchyTailJumpDensity, cauchyRightTailWeight, abs_of_nonneg hx,
        cauchyJumpWeight, h, hn]
  · have hp : ¬ cutoff < x := not_lt.mpr (hx.le.trans hCutoff.le)
    by_cases h : cutoff < -x <;>
      simp [cauchyTailJumpDensity, cauchyRightTailWeight, abs_of_nonpos hx.le,
        cauchyJumpWeight, h, hp]

private theorem integrable_cauchyTailJumpDensity {cutoff : ℝ} (hCutoff : 0 < cutoff) :
    Integrable (cauchyTailJumpDensity cutoff) := by
  have hRight := integrable_cauchyRightTailWeight hCutoff
  have hLeft : Integrable (fun x => cauchyRightTailWeight cutoff (-x)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hRight
  have hEq : cauchyTailJumpDensity cutoff = fun x =>
      cutoff / 2 * (cauchyRightTailWeight cutoff x + cauchyRightTailWeight cutoff (-x)) :=
    funext (cauchyTailJumpDensity_eq_add hCutoff)
  rw [hEq]
  exact (hRight.add hLeft).const_mul _

private theorem integral_comp_neg_volume {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → F) : (∫ x : ℝ, g (-x)) = ∫ x : ℝ, g x :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding g

theorem integral_cauchyTailJumpDensity {cutoff : ℝ} (hCutoff : 0 < cutoff) :
    (∫ x, cauchyTailJumpDensity cutoff x) = 1 := by
  have hRight := integrable_cauchyRightTailWeight hCutoff
  have hLeft : Integrable (fun x => cauchyRightTailWeight cutoff (-x)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hRight
  simp_rw [cauchyTailJumpDensity_eq_add hCutoff]
  rw [integral_const_mul, integral_add hRight hLeft, integral_comp_neg_volume]
  unfold cauchyRightTailWeight
  rw [integral_indicator measurableSet_Ioi, integral_cauchyJumpWeight_Ioi hCutoff]
  field_simp [hCutoff.ne']
  norm_num

theorem cauchyTailJumpMeasure_probability {cutoff : ℝ} (hCutoff : 0 < cutoff) :
    IsProbabilityMeasure (cauchyTailJumpMeasure cutoff) := by
  constructor
  rw [cauchyTailJumpMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_cauchyTailJumpDensity hCutoff)
      (Eventually.of_forall (cauchyTailJumpDensity_nonneg hCutoff.le)),
    integral_cauchyTailJumpDensity hCutoff, ENNReal.ofReal_one]

/-- `universalityperturbation2`: the large-jump mark density is dominated
by the full Cauchy density at the cutoff scale. -/
theorem cauchyTailJumpDensity_le_cauchyPDF {cutoff : ℝ} (hCutoff : 0 < cutoff) (x : ℝ) :
    cauchyTailJumpDensity cutoff x ≤ Real.pi * cauchyPDFReal 0 (Real.toNNReal cutoff) x := by
  have hCoeff := Real.coe_toNNReal cutoff hCutoff.le
  have hNe : cutoff.toNNReal ≠ 0 := fun h => hCutoff.ne' (by rw [← hCoeff, h]; rfl)
  unfold cauchyTailJumpDensity
  by_cases hx : cutoff < |x|
  · rw [ite_eq_left hx, cauchyPDFReal_def, sub_zero, hCoeff]
    change (cutoff / 2) * (x^2)⁻¹ ≤ Real.pi * (Real.pi⁻¹ * cutoff * (x^2 + cutoff^2)⁻¹)
    have hCancel : Real.pi * (Real.pi⁻¹ * cutoff * (x^2 + cutoff^2)⁻¹) =
        cutoff * (x^2 + cutoff^2)⁻¹ := by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul]
    rw [hCancel]
    have hx₀ : x ≠ 0 := abs_pos.mp (hCutoff.trans hx)
    have hSq : cutoff^2 ≤ x^2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ hCutoff.le hx.le 2
    have hDom : x^2 + cutoff^2 ≤ 2 * x^2 := by linarith only [hSq]
    calc
      _ = cutoff * (2 * x^2)⁻¹ := by field_simp [hx₀]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((inv_le_inv₀ (by positivity) (by positivity)).mpr hDom) hCutoff.le
  · rw [ite_eq_right hx]
    exact mul_nonneg Real.pi_pos.le (cauchyPDF_pos 0 hNe x).le

theorem cauchyTailJumpMeasure_le_cauchyMeasure {cutoff : ℝ} (hCutoff : 0 < cutoff) :
    cauchyTailJumpMeasure cutoff ≤ ENNReal.ofReal Real.pi • cauchyMeasure 0 (Real.toNNReal cutoff) := by
  have hCoeff := Real.coe_toNNReal cutoff hCutoff.le
  have hNe : cutoff.toNNReal ≠ 0 := fun h => hCutoff.ne' (by rw [← hCoeff, h]; rfl)
  rw [cauchyTailJumpMeasure, cauchyMeasure_of_scale_ne_zero 0 hNe,
    ← withDensity_smul _ (measurable_cauchyPDF 0 (Real.toNNReal cutoff))]
  apply withDensity_mono
  filter_upwards with x
  rw [Pi.smul_apply, smul_eq_mul, cauchyPDF_def, ← ENNReal.ofReal_mul Real.pi_pos.le]
  exact ENNReal.ofReal_le_ofReal (cauchyTailJumpDensity_le_cauchyPDF hCutoff x)

end LevyProbe
