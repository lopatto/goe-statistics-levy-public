module

public import Gaussian.DeformedShiftDenominatorStability
public import Gaussian.DeformedShiftSubordinatePole
public import Gaussian.DiagonalCharacteristic

/-! The reference denominator's inverse-square average is the physical characteristic mass. -/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexConjugate

namespace LevyProbe

/-- The physical free Stieltjes transform can be evaluated directly using
the diagonal entries, in either nonreal half-plane. -/
theorem deformedFreeStieltjesComplex_eq_diagonalStieltjesVector {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (hu : ∀ i j : Fin n, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0) :
    deformedFreeStieltjesComplex u t z =
      stieltjesVector (fun j => symmetricFill u j j) (deformedShiftSubordinatePoint u t z) := by
  let d := fun j => symmetricFill u j j
  have hUpper (q : ℂ) (hq : 0 < q.im) :
      deformedFreeStieltjesComplex u t q = stieltjesVector d (deformedShiftSubordinatePoint u t q) := by
    rw [deformedFreeStieltjesComplex_of_im_nonneg u t hq.le]
    have h := (stieltjesVector_diagonal_subordinatePoint hn u hu (E := q.re) (η := q.im) ht hq).2.symm
    have he : deformedShiftSubordinatePoint u t q = subordinatePoint u t q.re q.im := by
      simp only [deformedShiftSubordinatePoint,subordinatePoint,
        deformedFreeStieltjesComplex_of_im_nonneg u t hq.le,Complex.re_add_im]
    rwa [he]
  rcases lt_or_gt_of_ne hz with h | h
  · have hc : 0 < (conj z).im := by simpa only [Complex.conj_im,neg_pos] using h
    have he := hUpper (conj z) hc
    rw [deformedFreeStieltjesComplex_conj_of_im_ne_zero u t hz,deformedShiftSubordinatePoint_conj u t hz] at he
    have hSC (w : ℂ) : stieltjesVector d (conj w) = conj (stieltjesVector d w) := by
      simp only [stieltjesVector,map_mul,map_inv₀,map_natCast,map_sum,map_sub,Complex.conj_ofReal]
    rw [hSC] at he
    simpa only [Complex.conj_conj] using congrArg (fun v : ℂ => conj v) he
  · exact hUpper z h

/-- The reference inverse-square average obeys the exact finite-dimensional
Ward formula, even on the reflected spectral half-plane. -/
theorem deformedShift_referenceDenominator_ward_eq {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (hu : ∀ i j : Fin n, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0) :
    let m := deformedFreeStieltjesComplex u t z
    let r (j : Fin n) := z-(symmetricFill u j j : ℂ)+(t : ℂ)*m
    (t/(n : ℝ))*(∑ j, ‖(r j)⁻¹‖^2) = t*|m.im|/(|z.im|+t*|m.im|) := by
  intro m r
  let w := deformedShiftSubordinatePoint u t z
  let d := fun j => symmetricFill u j j
  let g := inversePole d w
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hPos : 0 < |z.im|+t*|m.im| := add_pos_of_pos_of_nonneg (abs_pos.mpr hz) (by positivity)
  have hEq (j : Fin n) : (r j)⁻¹ = -g j := by
    have h : r j = -((d j : ℂ)-w) := by unfold r d w deformedShiftSubordinatePoint m; ring
    rw [h,inv_neg]
    rfl
  have hW : |w.im| = |z.im|+t*|m.im| := by
    let j : Fin n := ⟨0,hn⟩
    have hj := abs_im_deformedShift_referenceDenominator hn u j ht hz
    have he : (r j).im = w.im := by
      simp only [r,w,deformedShiftSubordinatePoint,m,Complex.add_im,Complex.sub_im,Complex.ofReal_im,sub_zero]
    exact (congrArg abs he.symm).trans hj
  have hIm : m.im = (w.im/(n : ℝ))*(∑ j, ‖g j‖^2) := by
    change (deformedFreeStieltjesComplex u t z).im = _
    rw [deformedFreeStieltjesComplex_eq_diagonalStieltjesVector hn u hu ht hz,stieltjesVector_im,Fintype.card_fin]
    change _ = (w.im/(n : ℝ))*(∑ j, ‖inversePole d w j‖^2)
    simp_rw [← Complex.normSq_eq_norm_sq,inversePole,Complex.normSq_inv,div_eq_mul_inv,← Finset.mul_sum]
    ring
  have hImAbs : |m.im| = ((|z.im|+t*|m.im|)/(n : ℝ))*(∑ j, ‖g j‖^2) := by
    calc
      |m.im| = |(w.im/(n : ℝ))*(∑ j, ‖g j‖^2)| := congrArg abs hIm
      _ = _ := by rw [abs_mul,abs_div,hW,abs_of_pos hN,
        abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg ‖g j‖)]
  simp_rw [hEq,norm_neg]
  apply (eq_div_iff hPos.ne').2
  conv_rhs => rw [hImAbs]
  ring

/-- The positive original spectral height leaves less than one unit of
reference inverse-square mass after multiplication by the deformation time. -/
theorem deformedShift_referenceDenominator_ward_le_one {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (hu : ∀ i j : Fin n, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0) :
    let m := deformedFreeStieltjesComplex u t z
    let r (j : Fin n) := z-(symmetricFill u j j : ℂ)+(t : ℂ)*m
    (t/(n : ℝ))*(∑ j, ‖(r j)⁻¹‖^2) ≤ 1 := by
  intro m r
  rw [deformedShift_referenceDenominator_ward_eq hn u hu ht hz]
  exact (div_le_one (add_pos_of_pos_of_nonneg (abs_pos.mpr hz) (by positivity))).2
    (le_add_of_nonneg_left (abs_nonneg _))

end LevyProbe
