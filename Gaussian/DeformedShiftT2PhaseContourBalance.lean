module

public import Gaussian.DeformedShiftT2PhaseHeightBalance
public import Gaussian.DeformedShiftT1ContourBalance
public import Gaussian.ShiftHelfferPairedRectangle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The genuine phase error integrates with its three separate height profiles. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ComplexConjugate ContDiff Interval

namespace LevyProbe

/-- Apply the split contour identity to the sum of the Taylor,
reciprocal, and exceptional probability errors. -/
theorem norm_integral_deformedShiftT2_phase_positive_contour_le
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b ell q t h N A B U V D : ℝ} (hab : a ≤ b) (hEll : 0 < ell)
    (hEllQ : ell ≤ q) (hQt : q ≤ t) (hTh : t ≤ h) (hN : 0 < N) (hA : 0 < A)
    (hB : 0 ≤ B) (hU : 0 ≤ U) (hV : 0 ≤ V) (hD : 0 ≤ D)
    (ha : deriv f a = 0) (hb : deriv f b = 0)
    (hFlat : ∀ y ∈ [[ell,h]], χ y = 1) (hFlat' : ∀ y ∈ [[ell,h]], deriv χ y = 0)
    (hL₁ : (∫ x in a..b, |deriv f x|) ≤ B) (hL₂ : (∫ x in a..b, |deriv (deriv f) x|) ≤ B/q)
    {S : Set ℂ} (hS : IsOpen S)
    (hRect : ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]], (x:ℂ)+(y:ℂ)*Complex.I ∈ S)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F S)
    (hPoint : ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]], ‖F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      deformedShiftT2PhaseHeightProfile N t A U V D y) :
    ‖helfferDbarTwiceRectangleIntegral f χ a b ell h F‖ ≤
      B*(U*Real.sqrt (t/N)*(14*A+4+Real.log (h/t))+
        V*(2*A*Real.log (t/q)+4*A+2)+D*(Real.log (h/q)+3)) := by
  let E := deformedShiftT2PhaseHeightProfile N t A U V D
  let low := ∫ y in ell..q,y*E y
  let high := (∫ y in q..h,E y)+q*E q+h*E h
  have hq := hEll.trans_le hEllQ
  have ht := hq.trans_le hQt
  have hqh := hQt.trans hTh
  have hh := ht.trans_le hTh
  have hEllh := hEllQ.trans hqh
  have hE (y : ℝ) (hy : 0 < y) : 0 ≤ E y := by
    unfold E deformedShiftT2PhaseHeightProfile deformedShiftT2OuterHeightEnvelope
    positivity
  have hLow : 0 ≤ low := intervalIntegral.integral_nonneg hEllQ fun y hy =>
    mul_nonneg (hEll.trans_le hy.1).le (hE y (hEll.trans_le hy.1))
  have hHigh : 0 ≤ high := add_nonneg (add_nonneg
    (intervalIntegral.integral_nonneg hqh fun y hy => hE y (hq.trans_le hy.1))
    (mul_nonneg hq.le (hE q hq))) (mul_nonneg hh.le (hE h hh))
  have hNorm := norm_integral_interval_helfferDbarTwice_mul_split_le_on hf hχ hab hEll hEllQ hqh ha hb
    hFlat hFlat' hS hRect hF (continuousOn_deformedShiftT2PhaseHeightProfile hN ht hA hEll hEllh U V D) hPoint
  calc
    _ ≤ (B/q)*low+B*high := hNorm.trans (add_le_add
      (mul_le_mul_of_nonneg_right hL₂ hLow) (mul_le_mul_of_nonneg_right hL₁ hHigh))
    _ = B*(low/q+high) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (deformedShiftT2_phase_height_balance hN hA hEll hEllQ hQt hTh hU hV hD) hB

/-- Both signs of the phase error obey the same height bound after
reversing the characteristic frequency on the lower contour. -/
theorem norm_integral_deformedShiftT2_phase_paired_contour_le
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ) (hEven : ∀ y, χ (-y) = χ y)
    {a b ell q t h N A B U V D s : ℝ} (hab : a ≤ b) (hEll : 0 < ell)
    (hEllQ : ell ≤ q) (hQt : q ≤ t) (hTh : t ≤ h) (hN : 0 < N) (hA : 0 < A)
    (hB : 0 ≤ B) (hU : 0 ≤ U) (hV : 0 ≤ V) (hD : 0 ≤ D)
    (ha : deriv f a = 0) (hb : deriv f b = 0)
    (hFlat : ∀ y ∈ [[ell,h]], χ y = 1) (hFlat' : ∀ y ∈ [[ell,h]], deriv χ y = 0)
    (hL₁ : (∫ x in a..b, |deriv f x|) ≤ B) (hL₂ : (∫ x in a..b, |deriv (deriv f) x|) ≤ B/q)
    {S : Set ℂ} (hS : IsOpen S)
    (hRect : ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]], (x:ℂ)+(y:ℂ)*Complex.I ∈ S)
    {F : ℝ → ℂ → ℂ}
    (hF : ∀ r ∈ ({s,-s} : Set ℝ), DifferentiableOn ℂ (F r) S)
    (hReflect : ∀ z : ℂ, z.im ≠ 0 → F s (conj z) = conj (F (-s) z))
    (hPoint : ∀ r ∈ ({s,-s} : Set ℝ), ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]],
      ‖F r ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ deformedShiftT2PhaseHeightProfile N t A U V D y) :
    ‖helfferDbarTwiceTwoSignIntegral f χ a b ell h (F s)‖ ≤
      2*B*(U*Real.sqrt (t/N)*(14*A+4+Real.log (h/t))+
        V*(2*A*Real.log (t/q)+4*A+2)+D*(Real.log (h/q)+3)) := by
  let C := B*(U*Real.sqrt (t/N)*(14*A+4+Real.log (h/t))+
    V*(2*A*Real.log (t/q)+4*A+2)+D*(Real.log (h/q)+3))
  have hPos (r : ℝ) (hr : r ∈ ({s,-s} : Set ℝ)) :
      ‖helfferDbarTwiceRectangleIntegral f χ a b ell h (F r)‖ ≤ C :=
    norm_integral_deformedShiftT2_phase_positive_contour_le hf hχ hab hEll hEllQ hQt hTh
      hN hA hB hU hV hD ha hb hFlat hFlat' hL₁ hL₂ hS hRect (hF r hr) (hPoint r hr)
  have hLow := helfferDbarTwiceRectangleIntegral_lower_eq_conj_upper (f:=f) hEven hab hEll
    (hEllQ.trans (hQt.trans hTh)) hReflect
  unfold helfferDbarTwiceTwoSignIntegral
  rw [hLow]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_conj]
  exact (add_le_add (hPos s (by simp)) (hPos (-s) (by simp))).trans_eq (by unfold C; ring)

end LevyProbe
