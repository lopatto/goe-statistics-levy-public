module

public import Gaussian.DeformedShiftSchurQuadratic

/-! Exact Gaussian conditioning for the deleted trace response. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators Matrix

namespace LevyProbe

/-- Zeroing the deleted row and column leaves the true cavity resolvent
unchanged. -/
theorem minorResolvent_zeroSites_singleton {n : ℕ} (w : UpperEntries n)
    (i : Fin n) (E η : ℝ) :
    minorResolvent (zeroSites w {i}) i E η = minorResolvent w i E η := by
  let e : {a : Fin n // a ≠ i} → Fin n := Subtype.val
  have h : (complexifiedMatrix (zeroSites w {i})).submatrix e e =
      (complexifiedMatrix w).submatrix e e := by
    ext j k
    simp [e, complexifiedMatrix, RingHom.mapMatrix_apply, j.property, k.property]
  change ((complexifiedMatrix (zeroSites w {i})).submatrix e e -
    ((E : ℂ)+(η : ℂ)*Complex.I) • 1)⁻¹ =
    ((complexifiedMatrix w).submatrix e e - ((E : ℂ)+(η : ℂ)*Complex.I) • 1)⁻¹
  rw [h]


theorem measurable_minorResolvent_apply {n : ℕ} (i : Fin n)
    (j k : {a : Fin n // a ≠ i}) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Measurable (fun w : UpperEntries n => minorResolvent w i E η j k) := by
  have hEq : (fun w : UpperEntries n => minorResolvent w i E η j k) =
      fun w => resolventEntry (zeroSites w {i}) j.val k.val E η :=
    funext fun w => minorResolvent_apply_eq_padded w i j k E η hη
  rw [hEq]
  have h : Measurable (fun w : UpperEntries n => resolventEntry w j.val k.val E η) :=
    (continuous_resolventEntry j.val k.val E η hη).measurable
  exact h.comp (measurable_zeroSites {i})

/-- For any measurable minor-dependent test, the Gaussian row calculation
centers the squared-resolvent response by its cavity-square trace. -/
theorem integral_mul_deformedShiftSchurTraceResponse_centered_eq_zero
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (E : ℝ) {η : ℝ} (hη : 0 < η)
    (T : UpperEntries n → ℂ) (hT : Measurable T) :
    let F (w : UpperEntries n) := T (zeroSites w {i}) *
      (deformedShiftSchurTraceResponse w i E η -
        ((t/(n : ℝ) : ℝ) : ℂ) * (minorResolvent w i E η * minorResolvent w i E η).trace)
    Integrable F (gaussianFrom u t) → (∫ w, F w ∂gaussianFrom u t) = 0 := by
  intro F hF
  let D (w : UpperEntries n) := minorResolvent w i E η * minorResolvent w i E η
  have hD (j k : {a : Fin n // a ≠ i}) : Measurable (fun w => D w j k) := by
    simp only [D, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ =>
      (measurable_minorResolvent_apply i j l E hη.ne').mul
        (measurable_minorResolvent_apply i l k E hη.ne')
  have hEq (w : UpperEntries n) :
      realRowQuadraticForm (D (zeroSites w {i})) (fun j => symmetricFill w i j) =
        deformedShiftSchurTraceResponse w i E η := by
    rw [deformedShiftSchurTraceResponse_eq_realRowQuadraticForm w i E hη]
    unfold D
    rw [minorResolvent_zeroSites_singleton]
    congr 1
    funext j
    simp only [symmetricFill, min_comm, max_comm]
  have hTrace (w : UpperEntries n) : (D (zeroSites w {i})).trace = (D w).trace := by
    simp only [D, minorResolvent_zeroSites_singleton]
  have h := integral_mul_gaussianMinorRowCentered_eq_zero u hu i ht D hD T hT
  simpa only [F, hEq, hTrace, D] using h (by simpa only [F, hEq, hTrace, D] using hF)

end LevyProbe
