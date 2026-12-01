module

public import Gaussian.DeformedShiftVarianceContourHorizontalIntegral
public import Gaussian.DeformedShiftVarianceContourMixedWeights

/-! The mixed-sign Cauchy pole can be retained on the inner (O(t))
window while the remaining primitive has a uniform slice bound. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace LevyProbe

theorem norm_inv_deformedShiftVarianceContourPole_le_inv_gap
    {x y ε : ℝ} (hxy : x ≠ y) :
    ‖(((x-y:ℝ):ℂ)+(ε:ℂ)*Complex.I)⁻¹‖ ≤ |x-y|⁻¹ := by
  let u := ((x-y:ℝ):ℂ)+(ε:ℂ)*Complex.I
  have hu : |x-y| ≤ ‖u‖ := by
    simpa [u,Complex.mul_re] using Complex.abs_re_le_norm u
  have hd : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  change ‖u⁻¹‖ ≤ _
  rw [norm_inv]
  exact (inv_le_inv₀ (hd.trans_le hu) hd).mpr hu

theorem norm_deformedShiftVarianceContourMixedCutoff_le
    {t T x y ε C : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (hy : |y|+t ≤ T) {K : ℂ}
    (hNear : ‖K+(((x-y:ℝ):ℂ)+(ε:ℂ)*Complex.I)⁻¹‖ ≤ C/t)
    (hFar : t ≤ |x-y| → ‖K‖ ≤ C*Real.sqrt t/(|x-y| * Real.sqrt |x-y|)) :
    ‖K+(Icc (-T) T).indicator (fun v => (((v-y:ℝ):ℂ)+(ε:ℂ)*Complex.I)⁻¹) x‖ ≤
      C*deformedShiftVarianceContourEnvelope t (x-y)+(Icc (-T) T).indicator (fun _ => t⁻¹) x := by
  rcases le_or_gt |x-y| t with hNearDist | hFarDist
  · have hx : x ∈ Icc (-T) T := by
      apply abs_le.mp
      have h := abs_add_le (x-y) y
      rw [sub_add_cancel] at h
      linarith only [h,hNearDist,hy]
    rw [indicator_of_mem hx,indicator_of_mem hx]
    have h := (mul_le_mul_of_nonneg_left
      (inv_le_deformedShiftVarianceContourEnvelope_of_near hNearDist) hC)
    rw [← div_eq_mul_inv] at h
    exact hNear.trans (h.trans (le_add_of_nonneg_right (inv_nonneg.mpr ht.le)))
  · have hFarBound : ‖K‖ ≤ C*deformedShiftVarianceContourEnvelope t (x-y) := by
      rw [mul_div_assoc] at hFar
      exact (hFar hFarDist.le).trans (mul_le_mul_of_nonneg_left
        (inverse_power_le_deformedShiftVarianceContourEnvelope_of_far ht hFarDist) hC)
    by_cases hx : x ∈ Icc (-T) T
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      have hd : 0 < |x-y| := ht.trans hFarDist
      have hInv := norm_inv_deformedShiftVarianceContourPole_le_inv_gap
        (sub_ne_zero.mp (abs_pos.mp hd)) (ε:=ε)
      exact (norm_add_le _ _).trans (add_le_add hFarBound
        (hInv.trans ((inv_le_inv₀ hd ht).mpr hFarDist.le)))
    · simp only [indicator_of_notMem hx,add_zero]
      exact hFarBound

theorem integral_norm_deformedShiftVarianceContourMixedCutoff_le
    {t T a b y ε C : ℝ} (ht : 0 < t) (hC : 0 ≤ C) (hε : ε ≠ 0)
    (hy : |y|+t ≤ T) {K : ℝ → ℂ} (hK : ContinuousOn K (Icc a b))
    (hNear : ∀ x ∈ Icc a b, ‖K x+(((x-y:ℝ):ℂ)+(ε:ℂ)*Complex.I)⁻¹‖ ≤ C/t)
    (hFar : ∀ x ∈ Icc a b, t ≤ |x-y| → ‖K x‖ ≤ C*Real.sqrt t/(|x-y| * Real.sqrt |x-y|)) :
    (∫ x in Icc a b, ‖K x+(Icc (-T) T).indicator (fun v =>
      (((v-y:ℝ):ℂ)+(ε:ℂ)*Complex.I)⁻¹) x‖) ≤ 6*C+2*T/t := by
  let S := Icc a b
  let A := Icc (-T) T
  let P (x : ℝ) := (((x-y:ℝ):ℂ)+(ε:ℂ)*Complex.I)⁻¹
  let E (x : ℝ) := K x+A.indicator P x
  let M (x : ℝ) := deformedShiftVarianceContourEnvelope t (x-y)
  let J := A.indicator (fun _ => t⁻¹)
  have hT : 0 < T := ht.trans_le ((le_add_of_nonneg_left (abs_nonneg y)).trans hy)
  have hP : Continuous P := by
    have hDen : Continuous (fun x : ℝ => (((x-y:ℝ):ℂ)+(ε:ℂ)*Complex.I)) := by fun_prop
    refine hDen.inv₀ (fun x hx => ?_)
    exact hε (by simpa [Complex.mul_im] using congrArg Complex.im hx)
  have hJI : Integrable J := (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const (isCompact_Icc : IsCompact A).measure_lt_top.ne)
  have hMI : Integrable M := by
    simpa only [M,Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ) (-y)).integrable_comp_of_integrable
        (integrable_deformedShiftVarianceContourEnvelope ht)
  have hEI : IntegrableOn E S := (hK.integrableOn_compact isCompact_Icc).add
    ((integrable_indicator_iff measurableSet_Icc).2
      (hP.continuousOn.integrableOn_compact (isCompact_Icc : IsCompact A))).integrableOn
  have hJI' : (∫ x, J x) = 2*T/t := by
    unfold J A
    rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul,measureReal_def,Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith only [hT])]
    ring
  have hJbound : (∫ x in S, J x) ≤ 2*T/t := by
    rw [← hJI']
    exact setIntegral_le_integral hJI (ae_of_all _ (indicator_nonneg (fun _ _ => inv_nonneg.mpr ht.le)))
  change (∫ x in S, ‖E x‖) ≤ _
  calc
    _ ≤ ∫ x in S, C*M x+J x := by
      apply setIntegral_mono_on hEI.norm ((hMI.const_mul C).add hJI).integrableOn measurableSet_Icc
      intro x hx
      exact norm_deformedShiftVarianceContourMixedCutoff_le ht hC hy (hNear x hx) (hFar x hx)
    _ ≤ _ := by
      rw [integral_add (hMI.const_mul C).integrableOn hJI.integrableOn,integral_const_mul]
      have hEnv := integral_le_deformedShiftVarianceContourEnvelope_translate (a:=a) (b:=b) ht y
      exact add_le_add ((mul_le_mul_of_nonneg_left hEnv hC).trans_eq (mul_comm C 6)) hJbound

end LevyProbe
