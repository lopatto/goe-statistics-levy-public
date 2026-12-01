module

public import Gaussian.DeformedShiftDiagonalKernel

/-! The actual site-ordered reference sum in T2 is the derivative of the
same deterministic mixed kernel as the spectral sum. -/

@[expose] public section

noncomputable section

open Filter
open scoped BigOperators Topology

namespace LevyProbe

/-- The conditional Wick terms with the native diagonal reference
denominators give the weighted variance derivative with the actual sign. -/
theorem deformedShiftT2_diagonalKernel_eq_deriv
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    {t : ℝ} (ht : 0 < t) {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) (hne : z ≠ z') :
    let m := deformedFreeStieltjesComplex u t
    let D (v : ℂ) := (m z-m v)/(z-v)
    let A (q : ℂ) (j : Fin n) := q-(symmetricFill u j j : ℂ)+(t : ℂ)*m q
    let S (q : ℂ) := 1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t q
    let B := deformedShiftSubordinateProductTrace u t
    (n : ℂ)⁻¹*∑ j, ((A z j)⁻¹)^2/S z*
      (-(A z' j)⁻¹*((t : ℂ)^2*deriv D z')+
        ((A z' j)⁻¹)^2*(1+(t : ℂ)*deriv m z')*((t : ℂ)^2*D z'+t)) =
      deriv (fun v => ((t : ℂ)^2*D v+t)*deriv (fun q => B q v) z) z' := by
  intro m D A S B
  let g := deformedShiftDiagonalPole u t
  let P (q : ℂ) (j : Fin n) := (g q j)^2/S q
  let C := (t : ℂ)^2*deriv D z'
  let E := (t : ℂ)^2*D z'+t
  have hopen : IsOpen {q : ℂ | q.im ≠ 0} :=
    (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  have hFirst {v : ℂ} (hv : v.im ≠ 0) (hnv : z ≠ v) :
      deriv (fun q => B q v) z = (n : ℂ)⁻¹*∑ j, P z j*g v j := by
    have h := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hasDerivAt_deformedShiftDiagonalPole hn u ht hz j).mul_const (g v j)).const_mul ((n : ℂ)⁻¹)
    change HasDerivAt (fun q => deformedShiftDiagonalProductTrace u t q v)
      ((n : ℂ)⁻¹*∑ j, P z j*g v j) z at h
    refine (h.congr_of_eventuallyEq ?_).deriv
    filter_upwards [hopen.mem_nhds hz,eventually_ne_nhds hnv] with q hq hne'
    exact (deformedShiftDiagonalProductTrace_eq_subordinate hn u hu ht.le hq hv hne').symm
  have hSecond : HasDerivAt (fun v => deriv (fun q => B q v) z)
      ((n : ℂ)⁻¹*∑ j, P z j*P z' j) z' := by
    have h := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hasDerivAt_deformedShiftDiagonalPole hn u ht hz' j).const_mul (P z j)).const_mul ((n : ℂ)⁻¹)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hz',eventually_ne_nhds hne.symm] with v hv hvn
    exact hFirst hv hvn.symm
  have hD : HasDerivAt D (deriv D z') z' :=
    (hasDerivAt_deformedFreeStieltjes_dividedDifference_second hn u ht hz' hne).differentiableAt.hasDerivAt
  have hProd := (((hD.const_mul ((t : ℂ)^2)).add_const (t : ℂ)).mul hSecond).deriv
  change deriv (fun v => ((t : ℂ)^2*D v+t)*deriv (fun q => B q v) z) z' =
    C*deriv (fun q => B q z') z+E*((n : ℂ)⁻¹*∑ j, P z j*P z' j) at hProd
  rw [hFirst hz' hne] at hProd
  have hSt : 1+(t : ℂ)*deriv m z' = (S z')⁻¹ :=
    eq_inv_of_mul_eq_one_left (by
      simpa only [mul_comm] using deformedShiftSubordination_stability_mul_response hn u ht hz')
  have hPole (q : ℂ) (j : Fin n) : (A q j)⁻¹ = -g q j := by
    have h : A q j = -((symmetricFill u j j : ℂ)-deformedShiftSubordinatePoint u t q) := by
      unfold A deformedShiftSubordinatePoint m
      ring
    rw [h,inv_neg]
    rfl
  have hSummand (j : Fin n) : ((A z j)⁻¹)^2/S z*
      (-(A z' j)⁻¹*C+((A z' j)⁻¹)^2*(1+(t : ℂ)*deriv m z')*E) =
      C*(P z j*g z' j)+E*(P z j*P z' j) := by
    rw [hPole,hPole,hSt,neg_neg,neg_sq,neg_sq]
    unfold P
    simp only [div_eq_mul_inv]
    ring
  change (n : ℂ)⁻¹*∑ j, ((A z j)⁻¹)^2/S z*
      (-(A z' j)⁻¹*C+((A z' j)⁻¹)^2*(1+(t : ℂ)*deriv m z')*E) = _
  simp_rw [hSummand]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hProd]
  ring

end LevyProbe
