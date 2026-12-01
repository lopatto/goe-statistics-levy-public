module

public import Gaussian.DeformedShiftT1ContourBalance
public import Gaussian.DeformedShiftT2InnerHeightBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The combined T2 error has its positive inner contour estimate. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 850000

open MeasureTheory Set
open scoped ContDiff Interval

namespace LevyProbe

/-- The lower inner contour uses the test's second derivative and the
upper inner contour uses holomorphy of the combined error. The
Schur denominator supplies its time contribution everywhere. -/
theorem norm_integral_deformedShiftT2_inner_positive_contour_le
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b ell q h N t A B C_U C_V C_R : ℝ} (hab : a ≤ b) (hEll : 0 < ell)
    (hEllQ : ell ≤ q) (hQh : q ≤ h) (hN : 0 < N) (ht : 0 < t) (hA : 0 < A)
    (hB : 0 ≤ B) (hCU : 0 ≤ C_U) (hCV : 0 ≤ C_V) (hCR : 0 ≤ C_R)
    (ha : deriv f a = 0) (hb : deriv f b = 0)
    (hFlat : ∀ y ∈ [[ell,h]], χ y = 1) (hFlat' : ∀ y ∈ [[ell,h]], deriv χ y = 0)
    (hL₁ : (∫ x in a..b, |deriv f x|) ≤ B)
    (hL₂ : (∫ x in a..b, |deriv (deriv f) x|) ≤ B/q)
    {S : Set ℂ} (hS : IsOpen S)
    (hRect : ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]], (x : ℂ)+(y : ℂ)*Complex.I ∈ S)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F S) :
    let L (y : ℝ) := y+t/(2*A)
    (∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]], ‖F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      C_U*t/(L y*y^2)+C_V/(L y*y)+C_R*t/(Real.sqrt N*L y*y^((5:ℝ)/2))) →
    ‖∫ y in ell..h, ∫ x in a..b, helfferDbarTwice f χ x y*F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      2*A*B*(C_U*(Real.log (q/ell)+3)/q+C_V*(Real.log (h/q)+3)/t+
        6*C_R/(q*Real.sqrt (N*ell))) := by
  intro L hPoint
  have hq := hEll.trans_le hEllQ
  have hh := hq.trans_le hQh
  have hEllh := hEllQ.trans hQh
  let V := C_V/t
  let R := C_R/Real.sqrt N
  let E := deformedShiftT2InnerHeightEnvelope C_U V R
  let majorant (y : ℝ) := (2*A)*E y
  have hV : 0 ≤ V := by unfold V; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hE (y : ℝ) (hy : 0 < y) : 0 ≤ E y := by
    rw [show E y = C_U*(y⁻¹)^2+V*y⁻¹+R*(y^((5:ℝ)/2))⁻¹ from
      deformedShiftT2InnerHeightEnvelope_eq C_U V R hy]
    positivity
  have hBounds (x : ℝ) (hx : x ∈ [[a,b]]) (y : ℝ) (hy : y ∈ [[ell,h]]) :
      ‖F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ majorant y := by
    have hy' : y ∈ Icc ell h := by rwa [← uIcc_of_le hEllh]
    have hy₀ := hEll.trans_le hy'.1
    have hL : 0 < L y := by unfold L; positivity
    have hTime : t/L y ≤ 2*A := by
      apply (div_le_iff₀ hL).2
      calc
        _ = (2*A)*(t/(2*A)) := by field_simp [hA.ne']
        _ ≤ (2*A)*L y := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hy₀.le) (by positivity)
    calc
      _ ≤ C_U*t/(L y*y^2)+C_V/(L y*y)+C_R*t/(Real.sqrt N*L y*y^((5:ℝ)/2)) :=
        hPoint x hx y hy
      _ = (t/L y)*E y := by
        unfold E V R
        rw [deformedShiftT2InnerHeightEnvelope_eq _ _ _ hy₀]
        field_simp [ht.ne',hy₀.ne',hL.ne',(Real.sqrt_pos.mpr hN).ne',
          (Real.rpow_pos_of_pos hy₀ _).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hTime (hE y hy₀)
  have hCont : ContinuousOn majorant [[ell,h]] :=
    continuousOn_const.mul (continuousOn_deformedShiftT2InnerHeightEnvelope hEll hEllh C_U V R)
  have hNorm := norm_integral_interval_helfferDbarTwice_mul_split_le_on hf hχ hab hEll hEllQ hQh ha hb
    hFlat hFlat' hS hRect hF hCont hBounds
  let low := ∫ y in ell..q, y*E y
  let high := (∫ y in q..h, E y)+q*E q+h*E h
  have hLow : 0 ≤ low := intervalIntegral.integral_nonneg hEllQ fun y hy =>
    mul_nonneg (hEll.trans_le hy.1).le (hE y (hEll.trans_le hy.1))
  have hHigh : 0 ≤ high := add_nonneg (add_nonneg
    (intervalIntegral.integral_nonneg hQh fun y hy => hE y (hq.trans_le hy.1))
    (mul_nonneg hq.le (hE q hq))) (mul_nonneg hh.le (hE h hh))
  have hLowEq : (∫ y in ell..q, y*majorant y) = (2*A)*low := by
    unfold low
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    unfold majorant
    ring
  have hHighEq : (∫ y in q..h, majorant y)+q*majorant q+h*majorant h = (2*A)*high := by
    unfold high majorant
    rw [intervalIntegral.integral_const_mul]
    ring
  have hRaw :
      ‖∫ y in ell..h, ∫ x in a..b, helfferDbarTwice f χ x y*F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
        (∫ x in a..b, |deriv (deriv f) x|)*((2*A)*low)+(∫ x in a..b, |deriv f x|)*((2*A)*high) := by
    dsimp only at hNorm
    rwa [hLowEq,hHighEq] at hNorm
  have hLower : (1/q)*low ≤ C_U/q*Real.log (q/ell)+V+2*R/(q*Real.sqrt ell) :=
    deformedShiftT2_inner_lower_height_balance hEll hEllQ hV hR
  have hUpper : high ≤ 3*C_U/q+(Real.log (h/q)+2)*V+4*R/(q*Real.sqrt ell) :=
    deformedShiftT2_inner_upper_height_balance hEll hEllQ hQh hCU hR
  refine hRaw.trans ((add_le_add (mul_le_mul_of_nonneg_right hL₂ (by positivity : 0 ≤ (2*A)*low))
    (mul_le_mul_of_nonneg_right hL₁ (by positivity : 0 ≤ (2*A)*high))).trans ?_)
  calc
    _ = 2*A*B*((1/q)*low+high) := by ring
    _ ≤ 2*A*B*((C_U/q*Real.log (q/ell)+V+2*R/(q*Real.sqrt ell))+
        (3*C_U/q+(Real.log (h/q)+2)*V+4*R/(q*Real.sqrt ell))) :=
      mul_le_mul_of_nonneg_left (add_le_add hLower hUpper) (by positivity)
    _ = _ := by
      unfold V R
      rw [Real.sqrt_mul hN.le]
      field_simp [hq.ne',ht.ne',(Real.sqrt_pos.mpr hN).ne',(Real.sqrt_pos.mpr hEll).ne']
      ring

end LevyProbe
