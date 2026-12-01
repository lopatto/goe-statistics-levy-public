module

public import Gaussian.DeformedShiftT2KernelOrientation
public import Gaussian.DiagonalCharacteristic

/-! The site enumeration of the physical reference poles gives the same
subordination product and weighted derivatives as spectral enumeration. -/

@[expose] public section

noncomputable section

open Filter
open scoped BigOperators Topology ComplexConjugate

namespace LevyProbe

/-- The reference pole in its actual diagonal coordinate. -/
def deformedShiftDiagonalPole {n : ℕ} (u : UpperEntries n) (t : ℝ) (z : ℂ) (j : Fin n) : ℂ :=
  inversePole (fun i => symmetricFill u i i) (deformedShiftSubordinatePoint u t z) j

/-- The finite product trace in diagonal-coordinate order. -/
def deformedShiftDiagonalProductTrace {n : ℕ} (u : UpperEntries n) (t : ℝ) (z z' : ℂ) : ℂ :=
  (n : ℂ)⁻¹*∑ j, deformedShiftDiagonalPole u t z j*deformedShiftDiagonalPole u t z' j

/-- The native subordination equation holds with the site list on either
spectral half-plane, regardless of the site ordering. -/
theorem deformedFreeStieltjesComplex_eq_diagonalSubordinate {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0) :
    deformedFreeStieltjesComplex u t z =
      stieltjesVector (fun i => symmetricFill u i i) (deformedShiftSubordinatePoint u t z) := by
  let d := fun j => symmetricFill u j j
  have hUpper (q : ℂ) (hq : 0 < q.im) :
      deformedFreeStieltjesComplex u t q = stieltjesVector d (deformedShiftSubordinatePoint u t q) := by
    rw [deformedFreeStieltjesComplex_of_im_nonneg u t hq.le]
    have h := (stieltjesVector_diagonal_subordinatePoint hn u hu (E := q.re) ht hq).2
    have hqEq : deformedShiftSubordinatePoint u t q = subordinatePoint u t q.re q.im := by
      unfold deformedShiftSubordinatePoint subordinatePoint
      rw [deformedFreeStieltjesComplex_of_im_nonneg u t hq.le,Complex.re_add_im]
    rw [hqEq]
    exact h.symm
  rcases lt_or_gt_of_ne hz with h | h
  · have hz' : 0 < (conj z).im := by simpa only [Complex.conj_im,neg_pos] using h
    have h := hUpper (conj z) hz'
    rw [deformedFreeStieltjesComplex_conj_of_im_ne_zero u t hz,deformedShiftSubordinatePoint_conj u t hz] at h
    have hConj (w : ℂ) : stieltjesVector d (conj w) = conj (stieltjesVector d w) := by
      simp only [stieltjesVector,map_mul,map_inv₀,map_natCast,map_sum,map_sub,Complex.conj_ofReal]
    rw [hConj] at h
    simpa only [Complex.conj_conj] using congrArg (fun w : ℂ => conj w) h
  · exact hUpper z h

/-- The diagonal product trace is the same as the spectral product trace
at distinct nonreal parameters, with no ordering assumption. -/
theorem deformedShiftDiagonalProductTrace_eq_subordinate {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    {t : ℝ} (ht : 0 ≤ t) {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) (hne : z ≠ z') :
    deformedShiftDiagonalProductTrace u t z z' = deformedShiftSubordinateProductTrace u t z z' := by
  let w := deformedShiftSubordinatePoint u t z
  let w' := deformedShiftSubordinatePoint u t z'
  let d := fun j => symmetricFill u j j
  let g := deformedShiftDiagonalPole u t z
  let g' := deformedShiftDiagonalPole u t z'
  have hDiff : z-z'+(t : ℂ)*(deformedFreeStieltjesComplex u t z-deformedFreeStieltjesComplex u t z') = w-w' := by
    unfold w w' deformedShiftSubordinatePoint
    ring
  have h₀ : w-w' ≠ 0 := sub_ne_zero.mpr (deformedShiftSubordinatePoint_ne_of_ne hn u ht hz hz' hne)
  have hPole (q : ℂ) (hq : q.im ≠ 0) (j : Fin n) :
      (d j : ℂ)-deformedShiftSubordinatePoint u t q ≠ 0 := by
    intro h
    exact deformedShiftSubordinatePoint_im_ne_zero hn u ht hq
      (by simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,Complex.zero_im,neg_eq_zero] using congrArg Complex.im h)
  have hFrac (j : Fin n) : g j-g' j = (w-w')*(g j*g' j) := by
    change ((d j : ℂ)-w)⁻¹-((d j : ℂ)-w')⁻¹ =
      (w-w')*(((d j : ℂ)-w)⁻¹*((d j : ℂ)-w')⁻¹)
    have h1 : (d j : ℂ)-w ≠ 0 := hPole z hz j
    have h2 : (d j : ℂ)-w' ≠ 0 := hPole z' hz' j
    field_simp [h1,h2]
    ring
  rw [deformedShiftSubordinateProductTrace_eq_dividedDifference hn u ht hz hz' hne,hDiff,
    deformedFreeStieltjesComplex_eq_diagonalSubordinate hn u hu ht hz,
    deformedFreeStieltjesComplex_eq_diagonalSubordinate hn u hu ht hz']
  simp only [stieltjesVector,Fintype.card_fin]
  change (n : ℂ)⁻¹*∑ j, g j*g' j = ((n : ℂ)⁻¹*(∑ j, g j)-(n : ℂ)⁻¹*(∑ j, g' j))/(w-w')
  rw [← mul_sub,← Finset.sum_sub_distrib]
  simp only [hFrac,← Finset.mul_sum]
  field_simp [h₀]

/-- Actual diagonal coordinate differentiation inserts exactly the same
stability factor as in the spectral pole derivative. -/
theorem hasDerivAt_deformedShiftDiagonalPole {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0) (j : Fin n) :
    HasDerivAt (fun q => deformedShiftDiagonalPole u t q j)
      ((deformedShiftDiagonalPole u t z j)^2/(1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z)) z := by
  let m := deformedFreeStieltjesComplex u t
  let R := 1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z
  let w := deformedShiftSubordinatePoint u t
  let d := (symmetricFill u j j : ℂ)
  have hm : DifferentiableAt ℂ m z := differentiableAt_deformedFreeStieltjesComplex hn u ht hz
  have hw : HasDerivAt w (1+(t : ℂ)*deriv m z) z :=
    (hasDerivAt_id z).add (hm.hasDerivAt.const_mul _)
  have hD : d-w z ≠ 0 := by
    intro h
    exact deformedShiftSubordinatePoint_im_ne_zero hn u ht.le hz
      (by simpa only [d,w,Complex.sub_im,Complex.ofReal_im,zero_sub,Complex.zero_im,neg_eq_zero] using congrArg Complex.im h)
  have hR : 1+(t : ℂ)*deriv m z = R⁻¹ :=
    eq_inv_of_mul_eq_one_left (by
      simpa only [mul_comm] using deformedShiftSubordination_stability_mul_response hn u ht hz)
  rw [hR] at hw
  convert (hw.const_sub d).inv hD using 1
  · funext q
    rfl
  · change ((d-w z)⁻¹)^2/R = -(-R⁻¹)/(d-w z)^2
    simp only [neg_neg,div_eq_mul_inv,inv_pow]
    ring

end LevyProbe
