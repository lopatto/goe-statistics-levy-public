module

public import Gaussian.DeformedShiftVarianceContourAnalytic
public import Gaussian.DeformedShiftVarianceContourHorizontalIBP
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! The positive `S₂,₁` orientation arising from the actual
full-minus-minor centered reciprocal expansion. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

/-- The combination with the first differentiated quotient added, as in
the original finite centered reciprocal algebra. -/
def deformedShiftVarianceContourActual {n : ℕ} (u : UpperEntries n) (t : ℝ) (z w : ℂ) : ℂ :=
  ((t:ℂ)^2*deformedShiftFreeDividedDifference u t z w+t) *
    deriv (fun q => deriv (fun v => deformedShiftSubordinateProductTrace u t v q) z) w +
    deformedShiftVarianceContourCorrection u t z w

/-- On every nonreal pair, the actual three terms are exactly one
derivative. In particular the same-sign diagonal needs no omission. -/
theorem deformedShiftVarianceContourActual_eq_deriv
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    deformedShiftVarianceContourActual u t z w =
      deriv (deformedShiftVarianceContourPrimitive u t z) w := by
  have h := deformedShiftVarianceContourSigned_eq_deriv_sub_twice hn u ht hz hw
  calc
    _ = deformedShiftVarianceContourSigned u t z w + 2*deformedShiftVarianceContourCorrection u t z w := by
      unfold deformedShiftVarianceContourActual deformedShiftVarianceContourSigned
      ring
    _ = _ := by rw [h]; ring

/-- The first differentiated quotient cancels the product-rule term in
the horizontal integration by parts. The finite end terms remain exact. -/
theorem integral_Icc_helfferDbarTwice_mul_deformedShiftVarianceContourActual
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {a b y : ℝ} (hab : a ≤ b) (hy : y ≠ 0)
    {z : ℂ} (hz : z.im ≠ 0) :
    let w (x : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
    let A := helfferDbarTwice f χ
    let P := deformedShiftVarianceContourPrimitive u t z
    (∫ x in Icc a b, A x y * deformedShiftVarianceContourActual u t z (w x)) =
       A b y*P (w b)-A a y*P (w a) -
        ∫ x in Icc a b, helfferDbarTwice (deriv f) χ x y*P (w x) := by
  intro w A P
  let S := {v : ℂ | v.im ≠ 0}
  have hw (x : ℝ) : w x ∈ S := by simpa [w,S,Complex.mul_im] using hy
  have hEq (x : ℝ) : deformedShiftVarianceContourActual u t z (w x) = deriv P (w x) :=
    deformedShiftVarianceContourActual_eq_deriv hn u ht hz (hw x)
  have hL := (differentiableOn_deformedShiftVarianceContourKernels hn u ht).1
  have hP : DifferentiableOn ℂ P S :=
    hL.comp ((differentiableOn_const (c:=z) (s:=S)).prodMk differentiableOn_id)
      (fun _ hw' => ⟨hz,hw'⟩)
  simp_rw [hEq]
  exact integral_Icc_helfferDbarTwice_mul_deriv_holomorphic (χ:=χ) hf hab hy hP

end LevyProbe
