module

public import Gaussian.ShiftSpectralTraceComp
public import Gaussian.DeformedShiftMinorHelffer
public import Gaussian.DeformedShiftNonrealTraceResponse

/-! The genuine centered deletion covariance is holomorphic in the spectral parameter. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators Matrix

namespace LevyProbe

/-- The unnormalized trace of the full resolvent minus the true cavity trace. -/
def deformedShiftDeletionTrace {n : ℕ} (i : Fin n) (z : ℂ) (w : UpperEntries n) : ℂ :=
  (resolventMatrix w z.re z.im).trace-(minorResolvent w i z.re z.im).trace

theorem deformedShiftDeletionTrace_eq_normalized {n : ℕ} (i : Fin n)
    (z : ℂ) (w : UpperEntries n) :
    deformedShiftDeletionTrace i z w = (n : ℂ)*
      (traceResolvent w z.re z.im-normalizedMinorResolventTrace w i z.re z.im) := by
  have hN : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt i.isLt).ne'
  change _ = (n : ℂ)*((resolventMatrix w z.re z.im).trace/(n : ℂ)-
    (minorResolvent w i z.re z.im).trace/(n : ℂ))
  rw [← sub_div,mul_div_cancel₀ _ hN]
  rfl

theorem measurable_deformedShiftDeletionTrace {n : ℕ} (i : Fin n)
    {z : ℂ} (hz : z.im ≠ 0) :
    Measurable (deformedShiftDeletionTrace i z) := by
  unfold deformedShiftDeletionTrace Matrix.trace Matrix.diag
  exact (Finset.measurable_fun_sum _ fun j _ =>
    (continuous_resolventEntry j j z.re z.im hz).measurable).sub
      (Finset.measurable_fun_sum _ fun j _ => measurable_minorResolvent_apply i j j z.re hz)

theorem norm_deformedShiftDeletionTrace_le {n : ℕ} (i : Fin n)
    {z : ℂ} (hz : z.im ≠ 0) (w : UpperEntries n) :
    ‖deformedShiftDeletionTrace i z w‖ ≤ 2/|z.im| := by
  rw [deformedShiftDeletionTrace_eq_normalized,norm_mul,Complex.norm_natCast]
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  refine (mul_le_mul_of_nonneg_left (norm_traceResolvent_sub_normalizedMinor_le_inv_abs_height
    w i z.re hz) hN.le).trans_eq ?_
  field_simp [hN.ne',(abs_pos.mpr hz).ne']

/-- The true centered deletion trace under an arbitrary bounded tilt. -/
def deformedShiftComplexDeletionCovariance {n : ℕ} (μ : Measure (UpperEntries n))
    (i : Fin n) (W : UpperEntries n → ℂ) (z : ℂ) : ℂ :=
  ∫ w, W w*(deformedShiftDeletionTrace i z w-(∫ v, deformedShiftDeletionTrace i z v ∂μ)) ∂μ

/-- The zero pole of the padded eigenvalue is constant and thus cancels in
the centered deletion covariance at every nonreal point. -/
theorem deformedShiftComplexDeletionCovariance_eq_padded
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ] (i : Fin n)
    {W : UpperEntries n → ℂ} (hW : Measurable W) {M : ℝ} (hM : 0 ≤ M)
    (hWM : ∀ w, ‖W w‖ ≤ M) {z : ℂ} (hz : z.im ≠ 0) :
    let P (w : UpperEntries n) := zeroSites w {i}
    deformedShiftComplexDeletionCovariance μ i W z =
      (shiftComplexWeightedTraceComp μ id W z-shiftComplexWeightedTraceComp μ P W z) -
        (∫ w, W w ∂μ)*
          (shiftComplexWeightedTraceComp μ id (fun _ => 1) z-shiftComplexWeightedTraceComp μ P (fun _ => 1) z) := by
  intro P
  let D := deformedShiftDeletionTrace i z
  let X (w : UpperEntries n) := (resolventMatrix w z.re z.im).trace
  let Y (w : UpperEntries n) := (resolventMatrix (P w) z.re z.im).trace
  let Z (w : UpperEntries n) := X w-Y w
  let p₀ := helfferScalarResolvent 0 z.re z.im
  have hP : Measurable P := measurable_zeroSites {i}
  have hWInt : Integrable W μ := (integrable_const M).mono' hW.aestronglyMeasurable (ae_of_all _ hWM)
  have hXW : Integrable (fun w => W w*X w) μ :=
    integrable_shiftComplexWeightedTraceComp_integrand measurable_id hW hM hWM z.re hz
  have hYW : Integrable (fun w => W w*Y w) μ :=
    integrable_shiftComplexWeightedTraceComp_integrand hP hW hM hWM z.re hz
  have hOne (w : UpperEntries n) : ‖(1 : ℂ)‖ ≤ 1 := norm_one.le
  have hX : Integrable X μ := by
    simpa only [X,id_eq,one_mul] using
      integrable_shiftComplexWeightedTraceComp_integrand (μ := μ) measurable_id measurable_const zero_le_one hOne z.re hz
  have hY : Integrable Y μ := by
    simpa only [Y,one_mul] using
      integrable_shiftComplexWeightedTraceComp_integrand (μ := μ) hP measurable_const zero_le_one hOne z.re hz
  have hZ : Integrable Z μ := hX.sub hY
  have hPoint (w : UpperEntries n) : D w = Z w+p₀ := by
    have h := trace_resolventMatrix_zeroSites_singleton_eq_minor_add_zeroPole w i z.re hz
    dsimp only [D,Z,X,Y,P,p₀,deformedShiftDeletionTrace]
    rw [h]
    ring
  have hDmean : (∫ w, D w ∂μ) = (∫ w, Z w ∂μ)+p₀ := by
    simp_rw [hPoint]
    rw [integral_add hZ (integrable_const _),integral_const,probReal_univ,one_smul]
  have hEq (w : UpperEntries n) : D w-(∫ v, D v ∂μ) = Z w-(∫ v, Z v ∂μ) := by
    rw [hDmean,hPoint]
    ring
  have hZW : Integrable (fun w => W w*Z w) μ := hZ.bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWM)
  change (∫ w, W w*(D w-(∫ v, D v ∂μ)) ∂μ) = _
  simp_rw [hEq,mul_sub]
  rw [integral_sub hZW (hWInt.mul_const _),integral_mul_const]
  have hZWval : (∫ w, W w*Z w ∂μ) = (∫ w, W w*X w ∂μ)-(∫ w, W w*Y w ∂μ) := by
    simp only [Z,mul_sub]
    rw [integral_sub hXW hYW]
  rw [hZWval,show (∫ w, Z w ∂μ) = (∫ w, X w ∂μ)-(∫ w, Y w ∂μ) from integral_sub hX hY]
  have hX' := shiftComplexWeightedTraceComp_eq_integral_trace (μ := μ) measurable_id hW hM hWM z.re hz
  have hY' := shiftComplexWeightedTraceComp_eq_integral_trace (μ := μ) hP hW hM hWM z.re hz
  have hX₀ := shiftComplexWeightedTraceComp_eq_integral_trace (μ := μ) measurable_id measurable_const zero_le_one hOne z.re hz
  have hY₀ := shiftComplexWeightedTraceComp_eq_integral_trace (μ := μ) hP measurable_const zero_le_one hOne z.re hz
  simp only [Complex.re_add_im] at hX' hY' hX₀ hY₀
  rw [hX',hY',hX₀,hY₀]
  simp only [one_mul,X,Y,id_eq,mul_sub]

theorem differentiableOn_deformedShiftComplexDeletionCovariance
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ] (i : Fin n)
    {W : UpperEntries n → ℂ} (hW : Measurable W) {M : ℝ} (hM : 0 ≤ M)
    (hWM : ∀ w, ‖W w‖ ≤ M) :
    DifferentiableOn ℂ (deformedShiftComplexDeletionCovariance μ i W) {z : ℂ | z.im ≠ 0} := by
  let P (w : UpperEntries n) := zeroSites w {i}
  have hP : Measurable P := measurable_zeroSites {i}
  have hOne (w : UpperEntries n) : ‖(1 : ℂ)‖ ≤ 1 := norm_one.le
  have hX := differentiableOn_shiftComplexWeightedTraceComp (μ := μ) measurable_id hW hM hWM
  have hY := differentiableOn_shiftComplexWeightedTraceComp (μ := μ) hP hW hM hWM
  have hX₀ := differentiableOn_shiftComplexWeightedTraceComp (μ := μ) measurable_id measurable_const zero_le_one hOne
  have hY₀ := differentiableOn_shiftComplexWeightedTraceComp (μ := μ) hP measurable_const zero_le_one hOne
  apply ((hX.sub hY).sub ((hX₀.sub hY₀).const_mul (∫ w, W w ∂μ))).congr
  intro z hz
  exact deformedShiftComplexDeletionCovariance_eq_padded i hW hM hWM hz

end LevyProbe
