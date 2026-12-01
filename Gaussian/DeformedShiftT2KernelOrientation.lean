module

public import Gaussian.DeformedShiftWeightedVariance

/-! The sign of the first mixed kernel term from the true
full-minus-minor Schur response. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- The inverse of the reference Schur denominator is minus the
physical pole. -/
theorem inv_deformedShift_subordinate_reference_eq_neg_pole
    {n : ℕ} (u : UpperEntries n) (t : ℝ) (z : ℂ) (j : Fin n) :
    (deformedShiftSubordinatePoint u t z-(eigenvalue u j : ℂ))⁻¹ =
      -deformedShiftSubordinatePole u t z j := by
  rw [show deformedShiftSubordinatePoint u t z-(eigenvalue u j : ℂ) =
    -((eigenvalue u j : ℂ)-deformedShiftSubordinatePoint u t z) by ring,inv_neg]
  rfl

/-- The actual full-minus-minor linear response gives the sum of all
three weighted pole terms. The minus in the mixed Schur response combines
with the minus in the reference reciprocal. -/
theorem deformedShiftT2_referenceKernel_eq_deriv
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) (hne : z ≠ z') :
    let m := deformedFreeStieltjesComplex u t
    let D (v : ℂ) := (m z-m v)/(z-v)
    let A (q : ℂ) (j : Fin n) := deformedShiftSubordinatePoint u t q-(eigenvalue u j : ℂ)
    let S (q : ℂ) := 1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t q
    let B := deformedShiftSubordinateProductTrace u t
    (n : ℂ)⁻¹*∑ j, ((A z j)⁻¹)^2/S z*
      (-(A z' j)⁻¹*((t : ℂ)^2*deriv D z')+
        ((A z' j)⁻¹)^2*(1+(t : ℂ)*deriv m z')*((t : ℂ)^2*D z'+t)) =
      deriv (fun v => ((t : ℂ)^2*D v+t)*deriv (fun q => B q v) z) z' := by
  intro m D A S B
  let g := deformedShiftSubordinatePole u t
  let P (q : ℂ) (j : Fin n) := (g q j)^2/S q
  let C := (t : ℂ)^2*deriv D z'
  let E := (t : ℂ)^2*D z'+t
  have hSt := deformedShiftSubordination_stability_mul_response hn u ht hz'
  have hResponse : 1+(t : ℂ)*deriv m z' = (S z')⁻¹ :=
    eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hSt)
  have hPole (q : ℂ) (j : Fin n) : (A q j)⁻¹ = -g q j :=
    inv_deformedShift_subordinate_reference_eq_neg_pole u t q j
  have hPoly (j : Fin n) : ((A z j)⁻¹)^2/S z*
      (-(A z' j)⁻¹*C+((A z' j)⁻¹)^2*(1+(t : ℂ)*deriv m z')*E) =
      C*(P z j*g z' j)+E*(P z j*P z' j) := by
    rw [hPole,hPole,hResponse,neg_neg,neg_sq,neg_sq]
    unfold P
    simp only [div_eq_mul_inv]
    ring
  change (n : ℂ)⁻¹*∑ j, ((A z j)⁻¹)^2/S z*
      (-(A z' j)⁻¹*C+((A z' j)⁻¹)^2*(1+(t : ℂ)*deriv m z')*E) = _
  simp_rw [hPoly]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hD := (hasDerivAt_deformedShift_weightedVarianceKernel hn u ht hz hz' hne).deriv
  change _ = C*((n : ℂ)⁻¹*∑ j, P z j*g z' j)+E*((n : ℂ)⁻¹*∑ j, P z j*P z' j) at hD
  rw [hD]
  ring

end LevyProbe
