module

public import Gaussian.DeformedShiftDenominatorApproximation
import Gaussian.DiagonalResolventComplex

/-! The pointwise and expected LSY Schur denominators on both spectral half-planes. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace LevyProbe

/-- The imaginary part of the reference denominator is the original
height plus time times the physical free-convolution density. -/
theorem abs_im_deformedShift_referenceDenominator {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0) :
    |(z-(symmetricFill u i i : ℂ)+(t : ℂ)*deformedFreeStieltjesComplex u t z).im| =
      |z.im|+t*|(deformedFreeStieltjesComplex u t z).im| := by
  simp only [Complex.add_im,Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.mul_im,
    Complex.ofReal_re,zero_mul,add_zero]
  rcases lt_or_gt_of_ne hz with h | h
  · rw [deformedFreeStieltjesComplex_of_im_neg u t h,Complex.conj_im,abs_neg,abs_of_neg h]
    have hm := (freeStieltjes_isSubordination hn u (E := z.re) ht (neg_pos.mpr h)).1
    rw [abs_of_nonneg hm.le,abs_of_nonpos (by linarith only [h,mul_nonpos_of_nonneg_of_nonpos ht (neg_nonpos.mpr hm.le)])]
    ring
  · rw [deformedFreeStieltjesComplex_of_im_nonneg u t h.le,abs_of_pos h]
    have hm := (freeStieltjes_isSubordination hn u (E := z.re) ht h).1
    rw [abs_of_nonneg hm.le,abs_of_nonneg (add_nonneg h.le (mul_nonneg ht hm.le))]

/-- A denominator close to its stable free-convolution reference has the
scale of height plus time. This estimate applies to the ensemble mean
and also pathwise on any good event with the same closeness. -/
theorem abs_height_add_half_densityTime_le_norm_of_deformedShift_reference_close
    {n : ℕ} (u : UpperEntries n) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z x : ℂ} (hz : z.im ≠ 0)
    {c : ℝ} (hc : c ≤ |(deformedFreeStieltjesComplex u t z).im|)
    (hClose : ‖x-(z-(symmetricFill u i i : ℂ)+(t : ℂ)*deformedFreeStieltjesComplex u t z)‖ ≤ t*c/2) :
    |z.im|+t*c/2 ≤ ‖x‖ := by
  let a := z-(symmetricFill u i i : ℂ)+(t : ℂ)*deformedFreeStieltjesComplex u t z
  have hA : |z.im|+t*c ≤ ‖a‖ := by
    have h := add_le_add (le_refl |z.im|) (mul_le_mul_of_nonneg_left hc ht)
    exact (h.trans_eq (abs_im_deformedShift_referenceDenominator (Nat.zero_lt_of_lt i.isLt) u i ht hz).symm).trans
      (Complex.abs_im_le_norm a)
  have hAnon : ‖a‖ ≤ ‖x‖+‖x-a‖ := by
    calc
      ‖a‖ = ‖x+(a-x)‖ := congrArg norm (by ring)
      _ ≤ ‖x‖+‖x-a‖ := by simpa only [norm_sub_rev a x] using norm_add_le x (a-x)
  change ‖x-a‖ ≤ t*c/2 at hClose
  linarith only [hA,hAnon,hClose]

/-- A true Schur denominator has the global inverse-height floor even on
the complement of every local-law event. -/
theorem abs_height_le_norm_deformedShiftSchurDenominator
    {n : ℕ} (w : UpperEntries n) (i : Fin n) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    |η| ≤ ‖deformedShiftSchurDenominator w i E η‖ := by
  rcases lt_or_gt_of_ne hη with h | h
  · have hp : 0 < -η := neg_pos.mpr h
    have hD := diagonalResolventComplex_conj w i ((E : ℂ)+((-η : ℝ) : ℂ)*Complex.I)
    have hD' : diagonalResolvent w i E η = conj (diagonalResolvent w i E (-η)) := by
      simpa [diagonalResolventComplex,Complex.add_re,Complex.add_im,Complex.mul_im,Complex.mul_re] using hD
    have hEq : deformedShiftSchurDenominator w i E η = conj (deformedShiftSchurDenominator w i E (-η)) := by
      simp only [deformedShiftSchurDenominator,hD',map_neg,map_inv₀]
    rw [abs_of_neg h,hEq,Complex.norm_conj]
    exact (le_im_deformedShiftSchurDenominator w i E hp).trans (Complex.im_le_norm _)
  · rw [abs_of_pos h]
    exact (le_im_deformedShiftSchurDenominator w i E h).trans (Complex.im_le_norm _)

end LevyProbe
