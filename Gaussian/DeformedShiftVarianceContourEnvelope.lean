module

public import Gaussian.DeformedShiftVarianceContourFar
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Measure

/-! The same-height kernel estimates integrate against envelopes of
uniform total mass, independent of the Dyson time. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace LevyProbe

def deformedShiftVarianceContourRightEnvelope (t : ℝ) (x : ℝ) : ℝ :=
  (Ioi t).indicator (fun y => Real.sqrt t*y^(-(3/2):ℝ)) x

/-- A constant-width near part and two integrable inverse-power tails. -/
def deformedShiftVarianceContourEnvelope (t : ℝ) (x : ℝ) : ℝ :=
  (Icc (-t) t).indicator (fun _ => t⁻¹) x +
    deformedShiftVarianceContourRightEnvelope t x +
    deformedShiftVarianceContourRightEnvelope t (-x)

theorem deformedShiftVarianceContourEnvelope_nonneg (t x : ℝ) (ht : 0 < t) :
    0 ≤ deformedShiftVarianceContourEnvelope t x := by
  have hN : 0 ≤ (Icc (-t) t).indicator (fun _ => t⁻¹) x :=
    indicator_nonneg (fun _ _ => inv_nonneg.mpr ht.le) x
  have hR (y : ℝ) : 0 ≤ deformedShiftVarianceContourRightEnvelope t y := by
    unfold deformedShiftVarianceContourRightEnvelope
    exact indicator_nonneg (fun a (ha : a ∈ Ioi t) =>
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (ht.trans ha).le _)) y
  exact add_nonneg (add_nonneg hN (hR x)) (hR (-x))

theorem inv_le_deformedShiftVarianceContourEnvelope_of_near {t x : ℝ}
    (hx : |x| ≤ t) : t⁻¹ ≤ deformedShiftVarianceContourEnvelope t x := by
  have hx' := abs_le.mp hx
  have hPos : ¬ x ∈ Ioi t := not_lt.mpr hx'.2
  have hNeg : ¬ -x ∈ Ioi t := not_lt.mpr (by linarith only [hx'.1])
  simp only [deformedShiftVarianceContourEnvelope,deformedShiftVarianceContourRightEnvelope,
    indicator_of_mem (show x ∈ Icc (-t) t from hx'),indicator_of_notMem hPos,indicator_of_notMem hNeg,add_zero,le_refl]

theorem inverse_power_le_deformedShiftVarianceContourEnvelope_of_far {t x : ℝ}
    (ht : 0 < t) (hx : t < |x|) :
    Real.sqrt t/(|x| * Real.sqrt |x|) ≤ deformedShiftVarianceContourEnvelope t x := by
  have hd : 0 < |x| := ht.trans hx
  have hPow : Real.sqrt t/(|x| * Real.sqrt |x|) =
      Real.sqrt t*|x|^(-(3/2):ℝ) := by
    have hD : |x| * Real.sqrt |x| = |x|^(3/2:ℝ) := by
      calc
        _ = |x|^(1:ℝ) * |x|^(1/2:ℝ) := by rw [Real.rpow_one,Real.sqrt_eq_rpow]
        _ = _ := by rw [← Real.rpow_add hd,show (1:ℝ)+1/2=3/2 by norm_num]
    rw [hD,Real.rpow_neg hd.le,div_eq_mul_inv]
  have hNear : x ∉ Icc (-t) t := fun h => not_le_of_gt hx (abs_le.mpr h)
  unfold deformedShiftVarianceContourEnvelope deformedShiftVarianceContourRightEnvelope
  rw [hPow,indicator_of_notMem hNear,zero_add]
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    rw [indicator_of_mem (show x ∈ Ioi t from hx),indicator_of_notMem
      (show -x ∉ Ioi t from not_lt.mpr ((neg_nonpos.mpr h).trans ht.le)),add_zero]
  · rw [abs_of_neg h] at hx ⊢
    rw [indicator_of_notMem (show x ∉ Ioi t from not_lt.mpr (h.le.trans ht.le)),
      indicator_of_mem (show -x ∈ Ioi t from hx),zero_add]

private theorem integrable_deformedShiftVarianceContourRightEnvelope {t : ℝ} (ht : 0 < t) :
    Integrable (deformedShiftVarianceContourRightEnvelope t) :=
  (integrable_indicator_iff measurableSet_Ioi).2
    ((integrableOn_Ioi_rpow_of_lt (a:=(-(3/2):ℝ)) (by norm_num) ht).const_mul _)

private theorem integral_deformedShiftVarianceContourRightEnvelope {t : ℝ} (ht : 0 < t) :
    (∫ x, deformedShiftVarianceContourRightEnvelope t x) = 2 := by
  unfold deformedShiftVarianceContourRightEnvelope
  rw [integral_indicator measurableSet_Ioi,integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ)< -1) ht,
    show (-(3/2):ℝ)+1 = -(1/2) by norm_num,Real.rpow_neg ht.le,← Real.sqrt_eq_rpow]
  have hs := Real.sqrt_pos.mpr ht
  field_simp [hs.ne']

theorem integrable_deformedShiftVarianceContourEnvelope {t : ℝ} (ht : 0 < t) :
    Integrable (deformedShiftVarianceContourEnvelope t) := by
  have hNear : Integrable ((Icc (-t) t).indicator (fun _ => t⁻¹)) :=
    (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (isCompact_Icc : IsCompact (Icc (-t) t)).measure_lt_top.ne)
  have hRight := integrable_deformedShiftVarianceContourRightEnvelope ht
  have hLeft := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hRight
  exact (hNear.add hRight).add hLeft

theorem integral_deformedShiftVarianceContourEnvelope {t : ℝ} (ht : 0 < t) :
    (∫ x, deformedShiftVarianceContourEnvelope t x) = 6 := by
  let R := deformedShiftVarianceContourRightEnvelope t
  let N := (Icc (-t) t).indicator (fun _ => t⁻¹)
  have hNear : Integrable N := (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (isCompact_Icc : IsCompact (Icc (-t) t)).measure_lt_top.ne)
  have hRight : Integrable R := integrable_deformedShiftVarianceContourRightEnvelope ht
  have hLeft : Integrable (fun x => R (-x)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hRight
  have hSum : Integrable (fun x => N x+R x) := hNear.add hRight
  have hReflect : (∫ x : ℝ, R (-x)) = ∫ x, R x :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding R
  have hN : (∫ x, N x) = 2 := by
    unfold N
    rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul,measureReal_def,Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith only [ht])]
    field_simp [ht.ne']
    ring
  change (∫ x, N x+R x+R (-x)) = _
  rw [integral_add hSum hLeft,integral_add hNear hRight,hReflect,hN]
  norm_num [R,integral_deformedShiftVarianceContourRightEnvelope ht]

theorem integral_le_deformedShiftVarianceContourEnvelope_translate {t a b : ℝ}
    (ht : 0 < t) (y : ℝ) :
    (∫ x in Icc a b, deformedShiftVarianceContourEnvelope t (x-y)) ≤ 6 := by
  let P := deformedShiftVarianceContourEnvelope t
  have hP := integrable_deformedShiftVarianceContourEnvelope ht
  let hPres := measurePreserving_add_right (volume : Measure ℝ) (-y)
  have hInt : Integrable (fun x => P (x-y)) := by
    simpa only [Function.comp_def,sub_eq_add_neg] using hPres.integrable_comp_of_integrable hP
  have hShift : (∫ x : ℝ, P (x-y)) = ∫ x, P x := by
    simpa only [sub_eq_add_neg] using hPres.integral_comp
      (Homeomorph.addRight (-y)).isClosedEmbedding.measurableEmbedding P
  exact (setIntegral_le_integral hInt (ae_of_all _ fun _ =>
    deformedShiftVarianceContourEnvelope_nonneg t _ ht)).trans_eq
      (hShift.trans (integral_deformedShiftVarianceContourEnvelope ht))

theorem norm_integral_deformedShiftVarianceContour_le_envelope
    {t a b C : ℝ} (ht : 0 < t) (hC : 0 ≤ C) (y : ℝ) (f : ℝ → ℂ)
    (hf : IntegrableOn f (Icc a b))
    (hPoint : ∀ x ∈ Icc a b, ‖f x‖ ≤ C*deformedShiftVarianceContourEnvelope t (x-y)) :
    ‖∫ x in Icc a b, f x‖ ≤ 6*C := by
  let P := deformedShiftVarianceContourEnvelope t
  have hTranslate : Integrable (fun x => P (x-y)) := by
    simpa only [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ) (-y)).integrable_comp_of_integrable
        (integrable_deformedShiftVarianceContourEnvelope ht)
  calc
    _ ≤ ∫ x in Icc a b, ‖f x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Icc a b, C*P (x-y) :=
      setIntegral_mono_on hf.norm (hTranslate.const_mul C).integrableOn measurableSet_Icc hPoint
    _ ≤ _ := by
      rw [integral_const_mul,mul_comm (6:ℝ) C]
      exact mul_le_mul_of_nonneg_left (integral_le_deformedShiftVarianceContourEnvelope_translate ht y) hC

end LevyProbe
