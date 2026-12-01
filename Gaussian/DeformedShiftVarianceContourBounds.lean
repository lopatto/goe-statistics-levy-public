module

public import Gaussian.DeformedShiftVarianceContourPointwise
public import Gaussian.DeformedShiftSubordinateSeparation

/-! Pointwise near and far bounds for the primitives in LSY v4 §6.9. -/

@[expose] public section
noncomputable section

open Set

namespace LevyProbe

/-- The part of the variance primitive containing the physical divided difference. -/
def deformedShiftVarianceContourWeightedPrimitive {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (z w : ℂ) : ℂ :=
  (t:ℂ)^2*deformedShiftFreeDividedDifference u t z w *
    deriv (fun v => deformedShiftSubordinateProductTrace u t v w) z

theorem deformedShiftVarianceContourWeightedPrimitive_eq_sub {n : ℕ}
    (u : UpperEntries n) (t : ℝ) (z w : ℂ) :
    deformedShiftVarianceContourWeightedPrimitive u t z w =
      deformedShiftVarianceContourPrimitive u t z w -
        (t:ℂ)*deriv (fun v => deformedShiftSubordinateProductTrace u t v w) z := by
  unfold deformedShiftVarianceContourWeightedPrimitive deformedShiftVarianceContourPrimitive
  ring

theorem deformedShiftVarianceContourWeightedPrimitive_eq_mul {n : ℕ}
    (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t) {z w : ℂ}
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    deformedShiftVarianceContourWeightedPrimitive u t z w =
      ((t:ℂ)*deformedShiftSubordinateProductTrace u t z w)*
        deformedShiftVarianceContourPrimitive u t z w := by
  obtain ⟨_,hD⟩ := deformedShiftFreeDividedDifference_eq_productTrace_div hn u ht hz hw
  rw [deformedShiftVarianceContourWeightedPrimitive,
    deformedShiftVarianceContourPrimitive_eq hn u ht hz hw,hD]
  ring

/-- At separated horizontal points the weighted primitive has inverse
square decay. The extra product trace is essential for that decay. -/
theorem norm_deformedShiftVarianceContourWeightedPrimitive_far_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t) {z w : ℂ}
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) (hGap : z.re ≠ w.re)
    {b M A : ℝ} (hb : 0 < b)
    (hSep : b*|z.re-w.re| ≤ ‖deformedShiftSubordinatePoint u t z -
      deformedShiftSubordinatePoint u t w‖)
    (hMz : ‖deformedFreeStieltjesComplex u t z‖ ≤ M)
    (hMw : ‖deformedFreeStieltjesComplex u t w‖ ≤ M)
    (hDer : ‖1+(t:ℂ)*deriv (deformedFreeStieltjesComplex u t) z‖ ≤ A) :
    ‖deformedShiftVarianceContourWeightedPrimitive u t z w‖ ≤
      (2*M*(A/b+1)/b)*t/|z.re-w.re|^2 := by
  let m := deformedFreeStieltjesComplex u t
  let e := z-w
  let d := |z.re-w.re|
  let W := z-w+(t:ℂ)*(m z-m w)
  let P := deformedShiftVarianceContourPrimitive u t z w
  let B := deformedShiftSubordinateProductTrace u t z w
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hGap)
  have hzw : z ≠ w := fun h => hGap (congrArg Complex.re h)
  have hW : b*d ≤ ‖W‖ := by
    have hEq : W = deformedShiftSubordinatePoint u t z - deformedShiftSubordinatePoint u t w := by
      unfold W deformedShiftSubordinatePoint m
      ring
    exact hEq ▸ hSep
  have he : d ≤ ‖e‖ := Complex.abs_re_le_norm e
  have hP : ‖P‖ ≤ (A/b+1)/d := by
    rw [show P = (1+(t:ℂ)*deriv m z)/W-e⁻¹ from
      deformedShiftVarianceContourPrimitive_eq_subordinate_sub_physical_pole hn u ht hz hw hzw]
    apply (norm_sub_le _ _).trans
    rw [norm_div,norm_inv]
    have hA : 0 ≤ A := (norm_nonneg _).trans hDer
    calc
      _ ≤ A/(b*d)+d⁻¹ := add_le_add
        (div_le_div_of_nonneg_left hA (mul_pos hb hd) hW |>.trans' (div_le_div_of_nonneg_right hDer (norm_nonneg _)))
        ((inv_le_inv₀ (hd.trans_le he) hd).mpr he)
      _ = (A/b+1)/d := by rw [add_div,div_div,one_div]
  have hB : ‖B‖ ≤ 2*M/(b*d) := by
    rw [show B = (m z-m w)/W from deformedShiftSubordinateProductTrace_eq_dividedDifference hn u ht.le hz hw hzw]
    rw [norm_div]
    have hM : 0 ≤ M := (norm_nonneg _).trans hMz
    have hLe : ‖m z-m w‖ ≤ 2*M := (norm_sub_le _ _).trans (by linarith only [hMz,hMw])
    exact (div_le_div_of_nonneg_right hLe (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (mul_pos hb hd) hW)
  rw [deformedShiftVarianceContourWeightedPrimitive_eq_mul hn u ht hz hw,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg ht.le]
  change t*‖B‖*‖P‖ ≤ (2*M*(A/b+1)/b)*t/d^2
  calc
    _ ≤ t*(2*M/(b*d))*((A/b+1)/d) := by
      gcongr
      exact mul_nonneg ht.le ((norm_nonneg _).trans hB)
    _ = _ := by field_simp [hb.ne',hd.ne']

/-- A same-sign near pair is bounded by the physical difference quotient
and the Ward derivative estimate, including the removable diagonal. -/
theorem norm_deformedShiftVarianceContourWeightedPrimitive_near_same_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t) {z w : ℂ}
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) {b L G : ℝ} (hb : 0 < b) (hG : 0 ≤ G)
    (hStab : b ≤ ‖1-(t:ℂ)*deformedShiftSubordinatePoleSquareMean u t z‖)
    (hPole : ∀ j, ‖deformedShiftSubordinatePole u t z j‖ ≤ G/t)
    (hD : ‖deformedShiftFreeDividedDifference u t z w‖ ≤ L/t) :
    ‖deformedShiftVarianceContourWeightedPrimitive u t z w‖ ≤ (L*G/b)/t := by
  have hB := norm_deriv_deformedShiftSubordinateProductTrace_le hn u ht hz hw hb
    (div_nonneg hG ht.le) hStab hPole
  rw [deformedShiftVarianceContourWeightedPrimitive,norm_mul,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg ht.le]
  calc
    _ ≤ t^2*(L/t)*(G/t/(b*t)) := by
      gcongr
      exact mul_nonneg (sq_nonneg _) ((norm_nonneg _).trans hD)
    _ = _ := by field_simp [ht.ne',hb.ne']

/-- At a mixed-sign near pair the first piece is a unit simple Cauchy
pole plus a bounded-scale error. -/
theorem norm_deformedShiftVarianceContourWeightedPrimitive_add_physicalPole_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t) {z w : ℂ}
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) (hzw : z ≠ w)
    {b c A G : ℝ} (hb : 0 < b) (hc : 0 < c) (hG : 0 ≤ G)
    (hSep : c*t ≤ ‖deformedShiftSubordinatePoint u t z - deformedShiftSubordinatePoint u t w‖)
    (hStab : b ≤ ‖1-(t:ℂ)*deformedShiftSubordinatePoleSquareMean u t z‖)
    (hPole : ∀ j, ‖deformedShiftSubordinatePole u t z j‖ ≤ G/t)
    (hDer : ‖1+(t:ℂ)*deriv (deformedFreeStieltjesComplex u t) z‖ ≤ A) :
    ‖deformedShiftVarianceContourWeightedPrimitive u t z w+(z-w)⁻¹‖ ≤ (A/c+G/b)/t := by
  let m := deformedFreeStieltjesComplex u t
  let W := deformedShiftSubordinatePoint u t z-deformedShiftSubordinatePoint u t w
  have hEq : z-w+(t:ℂ)*(m z-m w) = W := by unfold W deformedShiftSubordinatePoint m; ring
  have hWD : 0 < ‖W‖ := (mul_pos hc ht).trans_le hSep
  have hR : ‖(1+(t:ℂ)*deriv m z)/W‖ ≤ A/(c*t) := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_right hDer hWD.le).trans
      (div_le_div_of_nonneg_left ((norm_nonneg _).trans hDer) (mul_pos hc ht) hSep)
  have hB := norm_deriv_deformedShiftSubordinateProductTrace_le hn u ht hz hw hb
    (div_nonneg hG ht.le) hStab hPole
  rw [deformedShiftVarianceContourWeightedPrimitive_eq_sub,
    deformedShiftVarianceContourPrimitive_eq_subordinate_sub_physical_pole hn u ht hz hw hzw,hEq]
  have hAlgebra (a d b' : ℂ) : (a-d)-b'+d = a-b' := by ring
  rw [hAlgebra]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
  calc
    _ ≤ A/(c*t)+t*(G/t/(b*t)) := add_le_add hR (mul_le_mul_of_nonneg_left hB ht.le)
    _ = _ := by field_simp [ht.ne',hb.ne',hc.ne']

end LevyProbe
