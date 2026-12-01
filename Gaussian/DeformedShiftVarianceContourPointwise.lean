module

public import Gaussian.DeformedShiftVarianceContourKernel
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The exact simple-pole splitting for the mixed-sign variance contour. -/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- The regularized difference of physical parameters and the
subordinated parameters separate exactly before taking any limit. -/
theorem deformedShiftVarianceContourPrimitive_eq_subordinate_sub_physical_pole
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) (hzw : z ≠ w) :
    let m := deformedFreeStieltjesComplex u t
    deformedShiftVarianceContourPrimitive u t z w =
      (1+(t:ℂ)*deriv m z)/(z-w+(t:ℂ)*(m z-m w))-(z-w)⁻¹ := by
  intro m
  let B := deformedShiftSubordinateProductTrace u t
  let e := z-w
  let δ := m z-m w
  let W := e+(t:ℂ)*δ
  have he : e ≠ 0 := sub_ne_zero.mpr hzw
  have hW : W ≠ 0 := by
    have h := sub_ne_zero.mpr (deformedShiftSubordinatePoint_ne_of_ne hn u ht.le hz hw hzw)
    unfold deformedShiftSubordinatePoint at h
    convert h using 1
    dsimp only [W,e,δ,m]
    ring
  have hB : B z w = δ/W :=
    deformedShiftSubordinateProductTrace_eq_dividedDifference hn u ht.le hz hw hzw
  have hT : 1-(t:ℂ)*B z w = e/W := by
    rw [hB]
    field_simp [hW]
    dsimp only [W]
    ring
  have hMd : HasDerivAt m (deriv m z) z :=
    (differentiableAt_deformedFreeStieltjesComplex hn u ht hz).hasDerivAt
  have hDelta := hMd.sub_const (m w)
  have hWderiv := ((hasDerivAt_id z).sub_const w).add (hDelta.const_mul (t:ℂ))
  have hQuot := hDelta.fun_div hWderiv hW
  have hS : IsOpen {v : ℂ | v.im ≠ 0} := (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  have hE : IsOpen ({w}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hBD := hQuot.congr_of_eventuallyEq (show (fun v => B v w) =ᶠ[𝓝 z]
      (fun v => (m v-m w)/(v-w+(t:ℂ)*(m v-m w))) from by
    filter_upwards [hS.mem_nhds hz,hE.mem_nhds hzw] with v hv hvw
    exact deformedShiftSubordinateProductTrace_eq_dividedDifference hn u ht.le hv hw hvw)
  have hBz : deriv (fun v => B v w) z =
      (deriv m z * W - δ*(1+(t:ℂ)*deriv m z))/W^2 := hBD.deriv
  rw [deformedShiftVarianceContourPrimitive_eq hn u ht hz hw]
  change (t:ℂ)/(1-(t:ℂ)*B z w)*deriv (fun v => B v w) z =
    (1+(t:ℂ)*deriv m z)/W-e⁻¹
  rw [hT,hBz]
  field_simp [he,hW]
  dsimp only [W]
  ring

theorem deformedShiftSubordinateProductTrace_symm_args {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (z w : ℂ) :
    deformedShiftSubordinateProductTrace u t z w = deformedShiftSubordinateProductTrace u t w z := by
  simp only [deformedShiftSubordinateProductTrace,mul_comm (deformedShiftSubordinatePole u t z _)]

/-- Differentiating the filled physical quotient keeps the
characteristic denominator squared, including at the diagonal. -/
theorem deriv_deformedShiftFreeDividedDifference_eq {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {t : ℝ} (ht : 0 < t) {z w : ℂ}
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    deriv (deformedShiftFreeDividedDifference u t z) w =
      deriv (fun v => deformedShiftSubordinateProductTrace u t v z) w /
        (1-(t:ℂ)*deformedShiftSubordinateProductTrace u t z w)^2 := by
  let B (v : ℂ) := deformedShiftSubordinateProductTrace u t z v
  let S := {v : ℂ | v.im ≠ 0}
  have hS : IsOpen S := (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  have h := (hasDerivAt_deformedShiftSubordinateProductTrace_first hn u ht (z' := z) hw).differentiableAt.hasDerivAt
  have hBw : HasDerivAt B (deriv (fun v => deformedShiftSubordinateProductTrace u t v z) w) w :=
    h.congr_of_eventuallyEq (Eventually.of_forall fun v => deformedShiftSubordinateProductTrace_symm_args u t z v)
  have hDen : 1-(t:ℂ)*B w ≠ 0 :=
    (deformedShiftFreeDividedDifference_eq_productTrace_div hn u ht hz hw).1
  have hD := hBw.fun_div ((hBw.const_mul (t:ℂ)).const_sub 1) hDen
  have hD' := hD.congr_of_eventuallyEq (show deformedShiftFreeDividedDifference u t z =ᶠ[𝓝 w]
      (fun v => B v/(1-(t:ℂ)*B v)) from by
    filter_upwards [hS.mem_nhds hw] with v hv
    exact (deformedShiftFreeDividedDifference_eq_productTrace_div hn u ht hz hv).2)
  rw [hD'.deriv]
  dsimp only [B]
  ring

/-- The full differentiated quotient correction is the product of the
two first-variable primitives with reversed arguments. -/
theorem deformedShiftVarianceContourCorrection_eq_primitive_mul_swap
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    deformedShiftVarianceContourCorrection u t z w =
      deformedShiftVarianceContourPrimitive u t z w * deformedShiftVarianceContourPrimitive u t w z := by
  let B := deformedShiftSubordinateProductTrace u t
  let V := 1-(t:ℂ)*B z w
  have hB : B w z = B z w := deformedShiftSubordinateProductTrace_symm_args u t w z
  unfold deformedShiftVarianceContourCorrection
  rw [deriv_deformedShiftFreeDividedDifference_eq hn u ht hz hw,
    deformedShiftVarianceContourPrimitive_eq hn u ht hz hw,
    deformedShiftVarianceContourPrimitive_eq hn u ht hw hz]
  change (t:ℂ)^2 *
      (deriv (fun v => B v z) w/V^2)*deriv (fun v => B v w) z =
    ((t:ℂ)/V*deriv (fun v => B v w) z) *
      ((t:ℂ)/(1-(t:ℂ)*B w z)*deriv (fun v => B v z) w)
  rw [hB]
  change _ = ((t:ℂ)/V*deriv (fun v => B v w) z) *
    ((t:ℂ)/V*deriv (fun v => B v z) w)
  simp only [div_eq_mul_inv]
  ring

end LevyProbe
