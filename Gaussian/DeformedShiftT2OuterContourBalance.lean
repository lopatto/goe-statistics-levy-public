module

public import Gaussian.DeformedShiftT2OuterHeightBalance
public import Gaussian.ShiftHelfferHolomorphicStripBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The analytic outer T2 contour retains the Ward factor and one logarithm. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ContDiff Interval

namespace LevyProbe

/-- For the outer Ward envelope the entire flat positive contour can
use horizontal integration by parts. Both endpoint terms retain the
same time scale as the interior height integral. -/
theorem norm_integral_deformedShiftT2_outer_positive_contour_le
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b ell h N t A B C : ℝ} (hab : a ≤ b) (hEll : 0 < ell)
    (hEllT : ell ≤ t) (hTh : t ≤ h) (hN : 0 < N) (ht : 0 < t) (hA : 0 < A)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (ha : deriv f a = 0) (hb : deriv f b = 0)
    (hFlat : ∀ y ∈ [[ell,h]], χ y = 1) (hFlat' : ∀ y ∈ [[ell,h]], deriv χ y = 0)
    (hL : (∫ x in a..b, |deriv f x|) ≤ B)
    {S : Set ℂ} (hS : IsOpen S)
    (hRect : ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]], (x : ℂ)+(y : ℂ)*Complex.I ∈ S)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F S)
    (hPoint : ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]], ‖F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      C*deformedShiftT2OuterHeightEnvelope N t A y) :
    ‖∫ y in ell..h, ∫ x in a..b, helfferDbarTwice f χ x y*F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      B*C*Real.sqrt (t/N)*(10*A+4+Real.log (h/t)) := by
  let E := deformedShiftT2OuterHeightEnvelope N t A
  let H (y : ℝ) := C*E y
  have hEllh := hEllT.trans hTh
  have hh := ht.trans_le hTh
  have hCont : ContinuousOn H [[ell,h]] :=
    continuousOn_const.mul (continuousOn_deformedShiftT2OuterHeightEnvelope hN ht hA hEll hEllh)
  have hAInt : IntervalIntegrable (fun y => |χ y| * H y) volume ell h :=
    (hχ.continuous.abs.continuousOn.mul hCont).intervalIntegrable
  have hZeroInt : IntervalIntegrable (fun y => |deriv χ y| * (0:ℝ)) volume ell h := by simp
  have hFlatInt : (∫ y in ell..h, |χ y| * H y) = ∫ y in ell..h, H y := by
    apply intervalIntegral.integral_congr
    intro y hy
    simp [hFlat y hy]
  have hNorm := norm_integral_interval_helfferDbarTwice_mul_of_holomorphic_both_edges_le_on
    hf hχ hab hEllh ha hb hS hRect hF hAInt hZeroInt
    (fun x hx y hy _ => hPoint x hx y hy) (fun _ _ y hy hc => False.elim (hc (hFlat' y hy)))
  dsimp only at hNorm
  rw [hFlatInt,hFlat ell left_mem_uIcc,hFlat h right_mem_uIcc,mul_one,mul_one,
    abs_of_pos hEll,abs_of_pos hh] at hNorm
  simp only [mul_zero,intervalIntegral.integral_zero,add_zero] at hNorm
  let p := (∫ y in ell..h, E y)+ell*E ell+h*E h
  have hPos (y : ℝ) (hy : 0 < y) : 0 ≤ E y := by unfold E deformedShiftT2OuterHeightEnvelope; positivity
  have hMass : 0 ≤ p := add_nonneg (add_nonneg
    (intervalIntegral.integral_nonneg hEllh fun y hy => hPos y (hEll.trans_le hy.1))
    (mul_nonneg hEll.le (hPos ell hEll))) (mul_nonneg hh.le (hPos h hh))
  have hFactor : (∫ y in ell..h,H y)+ell*H ell+h*H h = C*p := by
    unfold p H
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [hFactor] at hNorm
  refine hNorm.trans ((mul_le_mul_of_nonneg_right hL (mul_nonneg hC hMass)).trans ?_)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (deformedShiftT2_outer_height_balance hN ht hA hEll hEllT hTh)
    (mul_nonneg hB hC)).trans_eq (by ring)

end LevyProbe
