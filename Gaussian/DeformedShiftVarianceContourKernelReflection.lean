module

public import Gaussian.DeformedShiftVarianceContourActual
import Mathlib.Analysis.Calculus.Deriv.Star

/-! The analytic kernel preserves the real structure of the original
spectral statistic under simultaneous reflection of its arguments. -/

@[expose] public section
noncomputable section

open Filter Set Function
open scoped Topology ComplexConjugate

namespace LevyProbe

private theorem varianceContour_deriv_conj
    {F G : ℂ → ℂ} {z : ℂ} (hz : z.im ≠ 0) (hF : DifferentiableAt ℂ F z)
    (h : ∀ v : ℂ, v.im ≠ 0 → G (conj v) = conj (F v)) :
    deriv G (conj z) = conj (deriv F z) := by
  have ho : IsOpen {v : ℂ | v.im ≠ 0} :=
    Complex.continuous_im.isOpen_preimage _ isClosed_singleton.isOpen_compl
  have hzc : (conj z).im ≠ 0 := by simpa only [Complex.conj_im,neg_ne_zero] using hz
  have he : G =ᶠ[𝓝 (conj z)] conj ∘ F ∘ conj := by
    filter_upwards [ho.mem_nhds hzc] with v hv
    have hvc : (conj v).im ≠ 0 := by
      simpa only [Complex.conj_im,neg_ne_zero] using (show v.im ≠ 0 from hv)
    simpa only [Function.comp_apply,Complex.conj_conj] using h (conj v) hvc
  exact (hF.hasDerivAt.conj_conj.congr_of_eventuallyEq he).deriv

theorem deformedShiftSubordinateProductTrace_conj_pair {n : ℕ}
    (u : UpperEntries n) (t : ℝ) {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    deformedShiftSubordinateProductTrace u t (conj z) (conj w) =
      conj (deformedShiftSubordinateProductTrace u t z w) := by
  have hPole (v : ℂ) (hv : v.im ≠ 0) (j : Fin n) :
      deformedShiftSubordinatePole u t (conj v) j =
        conj (deformedShiftSubordinatePole u t v j) := by
    simp only [deformedShiftSubordinatePole,deformedShiftSubordinatePoint_conj u t hv,inversePole,
      map_inv₀,map_sub,Complex.conj_ofReal]
  simp only [deformedShiftSubordinateProductTrace,hPole z hz,hPole w hw,map_mul,map_inv₀,
    map_natCast,map_sum]

theorem deformedShiftVarianceContourPrimitive_conj {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {t : ℝ} (ht : 0 < t) {z w : ℂ}
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    deformedShiftVarianceContourPrimitive u t (conj z) (conj w) =
      conj (deformedShiftVarianceContourPrimitive u t z w) := by
  have hzc : (conj z).im ≠ 0 := by simpa only [Complex.conj_im,neg_ne_zero] using hz
  have hwc : (conj w).im ≠ 0 := by simpa only [Complex.conj_im,neg_ne_zero] using hw
  have hD := varianceContour_deriv_conj hz
    (hasDerivAt_deformedShiftSubordinateProductTrace_first hn u ht (z':=w) hz).differentiableAt
    (G := fun v => deformedShiftSubordinateProductTrace u t v (conj w))
    (fun v hv => deformedShiftSubordinateProductTrace_conj_pair u t hv hw)
  rw [deformedShiftVarianceContourPrimitive_eq hn u ht hzc hwc,
    deformedShiftVarianceContourPrimitive_eq hn u ht hz hw]
  simp only [deformedShiftSubordinateProductTrace_conj_pair u t hz hw,map_mul,map_div₀,
    map_sub,map_one,Complex.conj_ofReal,hD]

theorem deformedShiftVarianceContourActual_conj {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {t : ℝ} (ht : 0 < t) {z w : ℂ}
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    deformedShiftVarianceContourActual u t (conj z) (conj w) =
      conj (deformedShiftVarianceContourActual u t z w) := by
  have hzc : (conj z).im ≠ 0 := by simpa only [Complex.conj_im,neg_ne_zero] using hz
  have hwc : (conj w).im ≠ 0 := by simpa only [Complex.conj_im,neg_ne_zero] using hw
  let S := {v : ℂ | v.im ≠ 0}
  have hS : IsOpen S :=
    Complex.continuous_im.isOpen_preimage _ isClosed_singleton.isOpen_compl
  have hL := (differentiableOn_deformedShiftVarianceContourKernels hn u ht).1
  have hP : DifferentiableOn ℂ (deformedShiftVarianceContourPrimitive u t z) S :=
    hL.comp ((differentiableOn_const (c:=z) (s:=S)).prodMk differentiableOn_id)
      (fun _ hw' => ⟨hz,hw'⟩)
  rw [deformedShiftVarianceContourActual_eq_deriv hn u ht hzc hwc,
    deformedShiftVarianceContourActual_eq_deriv hn u ht hz hw]
  exact varianceContour_deriv_conj hw ((hP w hw).differentiableAt (hS.mem_nhds hw))
    (fun v hv => deformedShiftVarianceContourPrimitive_conj hn u ht hz hv)

end LevyProbe
