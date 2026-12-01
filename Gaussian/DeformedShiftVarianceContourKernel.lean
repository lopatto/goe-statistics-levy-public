module

public import Gaussian.DeformedShiftAnalyticKernel
public import Gaussian.DeformedShiftKernelWardBounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! The signed LSY v4 (6.127)–(6.128) combination on the entire nonreal
product domain, with the removable diagonal already filled. -/

@[expose] public section
noncomputable section

open Set Filter Function
open scoped BigOperators

namespace LevyProbe

/-- The primitive in the second spectral argument for the horizontal
integration by parts in (6.140)–(6.141). -/
def deformedShiftVarianceContourPrimitive {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (z w : ℂ) : ℂ :=
  ((t:ℂ)^2*deformedShiftFreeDividedDifference u t z w+t) *
    deriv (fun v => deformedShiftSubordinateProductTrace u t v w) z

/-- The differentiated ordinary quotient contribution `I₁,₁`. -/
def deformedShiftVarianceContourCorrection {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (z w : ℂ) : ℂ :=
  (t:ℂ)^2 * deriv (deformedShiftFreeDividedDifference u t z) w *
    deriv (fun v => deformedShiftSubordinateProductTrace u t v w) z

/-- The signed integrand of `-I₁,₁ + I₁,₂ + I₁,₃`, including the
removable same-sign diagonal. -/
def deformedShiftVarianceContourSigned {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (z w : ℂ) : ℂ :=
  ((t:ℂ)^2*deformedShiftFreeDividedDifference u t z w+t) *
    deriv (fun q => deriv (fun v => deformedShiftSubordinateProductTrace u t v q) z) w -
    deformedShiftVarianceContourCorrection u t z w

theorem deformedShiftVarianceContour_factor_eq {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {t : ℝ} (ht : 0 < t) {z w : ℂ}
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    (t:ℂ)^2*deformedShiftFreeDividedDifference u t z w+t =
      (t:ℂ)/(1-(t:ℂ)*deformedShiftSubordinateProductTrace u t z w) := by
  obtain ⟨hne,hD⟩ := deformedShiftFreeDividedDifference_eq_productTrace_div hn u ht hz hw
  rw [hD]
  field_simp [hne]
  ring

theorem deformedShiftVarianceContourPrimitive_eq {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {t : ℝ} (ht : 0 < t) {z w : ℂ}
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    deformedShiftVarianceContourPrimitive u t z w =
      ((t:ℂ)/(1-(t:ℂ)*deformedShiftSubordinateProductTrace u t z w)) *
        deriv (fun v => deformedShiftSubordinateProductTrace u t v w) z := by
  rw [deformedShiftVarianceContourPrimitive,deformedShiftVarianceContour_factor_eq hn u ht hz hw]

private theorem differentiableOn_deformedShiftFreeDividedDifference_second
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : z.im ≠ 0) :
    DifferentiableOn ℂ (deformedShiftFreeDividedDifference u t z) {w : ℂ | w.im ≠ 0} := by
  let S := {w : ℂ | w.im ≠ 0}
  have h := differentiableOn_deformedShiftFreeDividedDifference hn u ht
  have hP : DifferentiableOn ℂ (fun w : ℂ => (z,w)) S :=
    (differentiableOn_const (c:=z) (s:=S)).prodMk differentiableOn_id
  exact h.comp hP (fun _ hw => ⟨hz,hw⟩)

/-- The horizontal derivative of the primitive differs from the source
signed combination by twice the differentiated quotient term. -/
theorem deformedShiftVarianceContourSigned_eq_deriv_sub_twice
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    deformedShiftVarianceContourSigned u t z w =
      deriv (deformedShiftVarianceContourPrimitive u t z) w -
        2*deformedShiftVarianceContourCorrection u t z w := by
  let S := {v : ℂ | v.im ≠ 0}
  have hS : IsOpen S := (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  have hD := ((differentiableOn_deformedShiftFreeDividedDifference_second hn u ht hz) w hw).differentiableAt
    (hS.mem_nhds hw)
  have hB := hasDerivAt_deriv_deformedShiftSubordinateProductTrace hn u ht hz hw
  have hB' := hB.differentiableAt.hasDerivAt
  have h := ((hD.hasDerivAt.const_mul ((t:ℂ)^2)).add_const (t:ℂ)).mul hB'
  have hEq : deriv (deformedShiftVarianceContourPrimitive u t z) w =
      (t:ℂ)^2*deriv (deformedShiftFreeDividedDifference u t z) w *
        deriv (fun q => deformedShiftSubordinateProductTrace u t q w) z +
      ((t:ℂ)^2*deformedShiftFreeDividedDifference u t z w+t) *
        deriv (fun v => deriv (fun q => deformedShiftSubordinateProductTrace u t q v) z) w := h.deriv
  rw [hEq]
  unfold deformedShiftVarianceContourSigned deformedShiftVarianceContourCorrection
  ring

end LevyProbe
