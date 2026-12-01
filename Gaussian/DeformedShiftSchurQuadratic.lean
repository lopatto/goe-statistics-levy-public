module

public import Gaussian.DeformedShiftSchurTrace

/-! The deleted response is a Gaussian row quadratic form with the squared
cavity resolvent as coefficient. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace LevyProbe

/-- A principal-minor resolvent of a symmetric matrix is complex symmetric. -/
theorem transpose_minorResolvent_eq_self_of_ne {n : ℕ} (w : UpperEntries n)
    (i : Fin n) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    (minorResolvent w i E η)ᵀ = minorResolvent w i E η := by
  ext j k
  change minorResolvent w i E η k j = minorResolvent w i E η j k
  rw [minorResolvent_apply_eq_padded w i k j E η hη,
    minorResolvent_apply_eq_padded w i j k E η hη]
  exact resolventEntry_symmetric (zeroSites w {i}) k.val j.val E η

theorem transpose_minorResolvent_eq_self {n : ℕ} (w : UpperEntries n)
    (i : Fin n) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    (minorResolvent w i E η)ᵀ = minorResolvent w i E η :=
  transpose_minorResolvent_eq_self_of_ne w i E hη.ne'

/-- The expression obtained from matrix deletion is the quadratic form to
which conditional Gaussian row centering applies. -/
theorem deformedShiftSchurTraceResponse_eq_realRowQuadraticForm_of_ne
    {n : ℕ} (w : UpperEntries n) (i : Fin n) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    deformedShiftSchurTraceResponse w i E η =
      realRowQuadraticForm (minorResolvent w i E η * minorResolvent w i E η)
        (fun j => symmetricFill w j i) := by
  let G := minorResolvent w i E η
  let v : {a : Fin n // a ≠ i} → ℂ := fun j => (symmetricFill w j i : ℂ)
  change (∑ j, ((G *ᵥ v) j)^2) = v ⬝ᵥ ((G*G) *ᵥ v)
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    transpose_minorResolvent_eq_self_of_ne w i E hη]
  simp only [dotProduct, pow_two, G]

theorem deformedShiftSchurTraceResponse_eq_realRowQuadraticForm
    {n : ℕ} (w : UpperEntries n) (i : Fin n) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    deformedShiftSchurTraceResponse w i E η =
      realRowQuadraticForm (minorResolvent w i E η * minorResolvent w i E η)
        (fun j => symmetricFill w j i) :=
  deformedShiftSchurTraceResponse_eq_realRowQuadraticForm_of_ne w i E hη.ne'

end LevyProbe
