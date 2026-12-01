module

public import Gaussian.DeformedShiftVarianceContourRectangleIBP
public import Gaussian.DeformedShiftVarianceContourBounds
public import Gaussian.DeformedShiftVarianceContourDoubleGreen

/-! Area decomposition of the three variance terms `-I₁,₁ + I₁,₂ + I₁,₃`. The
weighted primitive leaves vertical edges, and the pure product trace
permits horizontal integration by parts in the other variable. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped ContDiff

namespace LevyProbe

theorem differentiableOn_deformedShiftVarianceContourWeightedPrimitive
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t) :
    let S := {z : ℂ | z.im ≠ 0}
    DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftVarianceContourWeightedPrimitive u t p.1 p.2)
      (S ×ˢ S) := by
  intro S
  have hS : IsOpen S := isOpen_ne_fun Complex.continuous_im continuous_const
  have hB := analyticOnNhd_deformedShiftSubordinateProductTrace hn u ht
  have hD := analyticOnNhd_deformedShiftFreeDividedDifference hn u ht
  have hC := analyticOnNhd_deriv_prod_first (hS.prod hS) hB
  exact (((analyticOnNhd_const (v := (t:ℂ)^2)).mul hD).mul hC).differentiableOn

/-- A two-rectangle Helffer–Sjöstrand area pairing with a deterministic kernel. -/
def deformedShiftVarianceContourAreaPair (f g χ : ℝ → ℝ) (D D' : Set (ℝ × ℝ))
    (K : ℂ → ℂ → ℂ) : ℂ :=
  ∫ p in D, ∫ q in D', helfferDbarTwice f χ p.1 p.2 * helfferDbarTwice g χ q.1 q.2 *
    K ((p.1:ℂ)+(p.2:ℂ)*Complex.I) ((q.1:ℂ)+(q.2:ℂ)*Complex.I)

theorem deformedShiftVarianceContourAreaPair_actual_eq_endpoint_sub
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hχ : ContDiff ℝ 1 χ)
    {a b r h ε H : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hNonreal : ∀ v ∈ Icc r h, v ≠ 0) (s : Bool) :
    let D := deformedShiftVarianceContourStrip a b ε H s
    let D' := Icc a b ×ˢ Icc r h
    let chart (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
    deformedShiftVarianceContourAreaPair f f χ D D' (deformedShiftVarianceContourActual u t) =
      ∫ p in D, helfferDbarTwice f χ p.1 p.2 *
        (deformedShiftVarianceContourEndpoint u t f χ a b r h (chart p) -
          ∫ q in D', helfferDbarTwice (deriv f) χ q.1 q.2*
            deformedShiftVarianceContourPrimitive u t (chart p) (chart q)) := by
  intro D D' chart
  unfold deformedShiftVarianceContourAreaPair
  apply setIntegral_congr_fun (show MeasurableSet D from by
    cases s <;> exact measurableSet_Icc.prod measurableSet_Icc)
  intro p hp
  have hZ : (chart p).im ≠ 0 := by
    have he : (chart p).im = p.2 := by simp [chart,Complex.mul_im]
    rw [he]
    cases s
    · exact (hp.2.2.trans_lt (neg_neg_of_pos hε)).ne
    · exact (hε.trans_le hp.2.1).ne'
  simp_rw [mul_assoc]
  rw [integral_const_mul,
    integral_helfferDbarTwice_mul_deformedShiftVarianceContourActual_rectangle hn u ht hf hχ hab hNonreal hZ]

end LevyProbe
