module

public import Gaussian.DeformedShiftSchurConditioning
public import Gaussian.ShiftHelfferTrace

/-! The padded minor differs from the actual resolvent trace by one
deterministic scalar pole. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace LevyProbe

/-- Zeroing one row and column inserts precisely the pole at the spectral
value zero at the deleted diagonal. -/
theorem diagonalResolvent_zeroSites_singleton_eq_zeroPole
    {n : ℕ} (w : UpperEntries n) (i : Fin n) (E : ℝ)
    {η : ℝ} (hη : η ≠ 0) :
    diagonalResolvent (zeroSites w {i}) i E η = helfferScalarResolvent 0 E η := by
  apply inv_injective
  rw [inv_diagonalResolvent_eq_schur (zeroSites w {i}) i E η hη]
  have h0 (j : Fin n) : complexifiedMatrix (zeroSites w {i}) j i = 0 := by
    simp [complexifiedMatrix, RingHom.mapMatrix_apply]
  have hRow : (fun j : {a : Fin n // a ≠ i} => complexifiedMatrix (zeroSites w {i}) j i) = 0 := by
    funext j
    exact h0 j
  rw [hRow]
  simp only [h0, star_zero, Matrix.mulVec_zero, dotProduct_zero, sub_zero,
    helfferScalarResolvent, Complex.ofReal_zero, inv_inv, sub_add_eq_sub_sub]

/-- The unnormalized padded trace is the true cavity trace plus the zero
pole. The pole drops out of the centered deletion statistic. -/
theorem trace_resolventMatrix_zeroSites_singleton_eq_minor_add_zeroPole
    {n : ℕ} (w : UpperEntries n) (i : Fin n) (E : ℝ)
    {η : ℝ} (hη : η ≠ 0) :
    Matrix.trace (resolventMatrix (zeroSites w {i}) E η) =
      Matrix.trace (minorResolvent w i E η) + helfferScalarResolvent 0 E η := by
  change (∑ j, diagonalResolvent (zeroSites w {i}) j E η) =
    (∑ j, minorResolvent w i E η j j) + helfferScalarResolvent 0 E η
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i, diagonalResolvent_zeroSites_singleton_eq_zeroPole w i E hη,
    add_comm (helfferScalarResolvent 0 E η)]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (minorResolvent_apply_eq_padded w i j j E η hη).symm

end LevyProbe
