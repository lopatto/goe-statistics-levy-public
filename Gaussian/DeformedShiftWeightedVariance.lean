module

public import Gaussian.DeformedShiftVarianceKernelAlgebra

/-! The three stability-weighted terms in LSY v4 (6.51)–(6.53) combine
by differentiating the finite product trace. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- The ordinary difference quotient is holomorphic at nonreal
parameters distinct from the first spectral parameter. -/
theorem hasDerivAt_deformedFreeStieltjes_dividedDifference_second
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z z' : ℂ} (hz' : z'.im ≠ 0) (hne : z ≠ z') :
    let m := deformedFreeStieltjesComplex u t
    HasDerivAt (fun v => (m z-m v)/(z-v))
      ((m z-m z'-deriv m z'*(z-z'))/(z-z')^2) z' := by
  intro m
  have hm : HasDerivAt m (deriv m z') z' :=
    (differentiableAt_deformedFreeStieltjesComplex hn u ht hz').hasDerivAt
  convert (hm.const_sub (m z)).div ((hasDerivAt_id z').const_sub z) (sub_ne_zero.mpr hne) using 1
  · funext v
    rfl
  · simp only [id_eq]
    ring

/-- The source's three weighted pole sums are the derivative of
the product of the ordinary difference quotient factor and the first
derivative of the characteristic difference quotient. This gives
the cancellation in the integration by parts from (6.140)–(6.141). -/
theorem hasDerivAt_deformedShift_weightedVarianceKernel
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) (hne : z ≠ z') :
    let m := deformedFreeStieltjesComplex u t
    let D (v : ℂ) := (m z-m v)/(z-v)
    let g := deformedShiftSubordinatePole u t
    let P (q : ℂ) (j : Fin n) := (g q j)^2/
      (1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t q)
    let B := deformedShiftSubordinateProductTrace u t
    HasDerivAt (fun v => ((t : ℂ)^2*D v+t)*deriv (fun q => B q v) z)
      ((t : ℂ)^2*deriv D z'*((n : ℂ)⁻¹*∑ j, P z j*g z' j) +
        ((t : ℂ)^2*D z'+t)*((n : ℂ)⁻¹*∑ j, P z j*P z' j)) z' := by
  intro m D g P B
  have hD : HasDerivAt D (deriv D z') z' :=
    (hasDerivAt_deformedFreeStieltjes_dividedDifference_second hn u ht hz' hne).differentiableAt.hasDerivAt
  have hB := hasDerivAt_deriv_deformedShiftSubordinateProductTrace hn u ht hz hz'
  have hp : deriv (fun q => B q z') z = (n : ℂ)⁻¹*∑ j, P z j*g z' j :=
    (hasDerivAt_deformedShiftSubordinateProductTrace_first hn u ht hz).deriv
  have h := ((hD.const_mul ((t : ℂ)^2)).add_const (t : ℂ)).mul hB
  dsimp only at h
  rw [hp] at h
  convert h using 1

/-- At distinct nonreal parameters, the product-trace factor multiplied by
the ordinary quotient denominator equals the ordinary quotient itself. -/
theorem deformedShiftSubordinateProductTrace_mul_one_add_dividedDifference
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 ≤ t)
    {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) (hne : z ≠ z') :
    let m := deformedFreeStieltjesComplex u t
    let D := (m z-m z')/(z-z')
    deformedShiftSubordinateProductTrace u t z z'*(1+(t : ℂ)*D) = D := by
  intro m D
  have hd : z-z' ≠ 0 := sub_ne_zero.mpr hne
  have hw : z-z'+(t : ℂ)*(m z-m z') ≠ 0 := by
    have h := sub_ne_zero.mpr (deformedShiftSubordinatePoint_ne_of_ne hn u ht hz hz' hne)
    unfold deformedShiftSubordinatePoint at h
    convert h using 1
    ring
  rw [deformedShiftSubordinateProductTrace_eq_dividedDifference hn u ht hz hz' hne]
  change (m z-m z')/(z-z'+(t : ℂ)*(m z-m z'))*(1+(t : ℂ)*((m z-m z')/(z-z'))) = _
  dsimp only [D]
  let d := m z-m z'
  let e := z-z'
  let w := e+(t : ℂ)*d
  change d/w*(1+(t : ℂ)*(d/e)) = d/e
  have h : 1+(t : ℂ)*(d/e) = w/e := by
    dsimp only [w]
    rw [add_div,div_self hd]
    ring
  rw [h]
  rw [div_mul_div_comm,mul_comm w e]
  exact mul_div_mul_right _ _ hw

end LevyProbe
