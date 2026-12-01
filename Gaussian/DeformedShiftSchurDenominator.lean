module

public import Gaussian.DeformedShiftSchurTrace

/-! The exact source denominator and its relation to the trace response. -/

@[expose] public section

noncomputable section

open scoped Matrix

namespace LevyProbe

/-- The sign convention of LSY (6.30) is opposite the reciprocal diagonal
resolvent. -/
def deformedShiftSchurDenominator {n : ℕ} (w : UpperEntries n)
    (i : Fin n) (E η : ℝ) : ℂ :=
  -(diagonalResolvent w i E η)⁻¹

theorem inv_deformedShiftSchurDenominator_eq_neg_diagonalResolvent
    {n : ℕ} (w : UpperEntries n) (i : Fin n) (E η : ℝ) :
    (deformedShiftSchurDenominator w i E η)⁻¹ = -diagonalResolvent w i E η := by
  simp only [deformedShiftSchurDenominator, inv_neg, inv_inv]

/-- The exact scalar denominator includes the individual diagonal
increment and the true cavity Gaussian row quadratic. -/
theorem deformedShiftSchurDenominator_eq_quadratic
    {n : ℕ} (w : UpperEntries n) (i : Fin n) (E : ℝ)
    {η : ℝ} (hη : η ≠ 0) :
    deformedShiftSchurDenominator w i E η =
      ((E : ℂ)+(η : ℂ)*Complex.I) - Complex.ofReal (symmetricFill w i i) +
        realRowQuadraticForm (minorResolvent w i E η) (fun j => symmetricFill w j i) := by
  unfold deformedShiftSchurDenominator
  rw [inv_diagonalResolvent_eq_schur w i E η hη]
  have hRow : star (fun j : {a : Fin n // a ≠ i} => complexifiedMatrix w j i) =
      fun j : {a : Fin n // a ≠ i} => (symmetricFill w j i : ℂ) := by
    funext j
    simp [Pi.star_apply, complexifiedMatrix, RingHom.mapMatrix_apply]
  rw [hRow]
  change -((symmetricFill w i i : ℂ) - ((E : ℂ)+(η : ℂ)*Complex.I) -
      realRowQuadraticForm (minorResolvent w i E η) (fun j => symmetricFill w j i)) = _
  ring

/-- LSY (6.34) in its exact denominator and response normalization. -/
theorem traceResolvent_sub_normalizedMinor_eq_schurDenominator
    {n : ℕ} (w : UpperEntries n) (i : Fin n) (E : ℝ)
    {η : ℝ} (hη : 0 < η) :
    (n : ℂ)*(traceResolvent w E η-normalizedMinorResolventTrace w i E η) =
      -(deformedShiftSchurDenominator w i E η)⁻¹*(1+deformedShiftSchurTraceResponse w i E η) := by
  rw [traceResolvent_sub_normalizedMinor_eq_schurTraceResponse w i E hη,
    inv_deformedShiftSchurDenominator_eq_neg_diagonalResolvent, neg_neg]

end LevyProbe
