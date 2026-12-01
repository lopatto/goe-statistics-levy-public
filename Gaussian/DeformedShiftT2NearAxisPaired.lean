module

public import Gaussian.DeformedShiftT2NearAxisHolomorphic
public import Gaussian.DeformedShiftT2OuterPairedContour

/-! The actual signed near-axis T2 contour keeps the two measured
outer Ward factors and both edges on either side of the real axis. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Interval BigOperators

namespace LevyProbe

theorem norm_integral_deformedShiftT2NearAxisSolved_paired_contour_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 < t) {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hEven : Function.Even χ) (hD : Integrable (deriv (deriv f))) (s : ℝ)
    {ell h a b A B c₀ C M : ℝ}
    (hab : a ≤ b) (hEll : 0 < ell) (hEllT : ell ≤ t) (hTh : t ≤ h)
    (hA : 0 < A) (hB : 0 ≤ B) (hc₀ : 0 < c₀) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (ha : deriv f a=0) (hb : deriv f b=0)
    (hFlatNear : ∀ y, |y| ≤ ell → χ y=1 ∧ deriv χ y=0)
    (hFlat : ∀ y ∈ [[ell,h]], χ y=1) (hFlat' : ∀ y ∈ [[ell,h]], deriv χ y=0)
    (hL : (∫ x in a..b, |deriv f x|) ≤ B)
    (hStab : ∀ z : ℂ, z.re ∈ [[a,b]] → |z.im| ∈ [[ell,h]] →
      c₀ ≤ ‖1-deformedShiftExpectedSchurResponse u t z‖)
    (hWard : ∀ z : ℂ, z.re ∈ [[a,b]] → |z.im| ∈ [[ell,h]] →
      (∑ i : Fin n, ‖(deformedShiftMeanSchurDenominator u i t z)⁻¹‖^2)/(n:ℝ) ≤
        C/(|z.im| + t/(2*A)))
    (hMoment : ∀ z : ℂ, z.re ∈ [[a,b]] → |z.im| ∈ [[ell,h]] → ∀ i : Fin n,
      (∫ w, ‖deformedShiftSchurDenominator w i z.re z.im-
        deformedShiftMeanSchurDenominator u i t z‖ ∂gaussianFrom u t) ≤
          M*(t/Real.sqrt ((n:ℝ)*|z.im|)+Real.sqrt (t/(n:ℝ)))) :
    let F := deformedShiftT2NearAxisSolved u t f χ ell s
    let z (x y : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
    ‖(∫ y in ell..h, ∫ x in a..b, helfferDbarTwice f χ x y*F (z x y))+
      (∫ y in (-h)..(-ell), ∫ x in a..b, helfferDbarTwice f χ x y*F (z x y))‖ ≤
      (16*C*M/c₀)*B*ell*(∫ x, |deriv (deriv f) x|)*Real.sqrt ((n:ℝ)*t)*
        (10*A+4+Real.log (h/t)) := by
  intro F z
  let S := {w : ℂ | w.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t w ≠ 0}
  let D₂ := ∫ x, |deriv (deriv f) x|
  let N := (n:ℝ)
  let K := (8*ell*D₂)*N*C*M/c₀
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hD₂ : 0 ≤ D₂ := integral_nonneg fun _ => abs_nonneg _
  have hK : 0 ≤ K := by unfold K; positivity
  have hS : IsOpen S := isOpen_deformedShiftSchurStability_nonzero u hu ht.le
  have hY (y : ℝ) (hy : y ∈ [[ell,h]]) : 0 < y := by
    rw [uIcc_of_le (hEllT.trans hTh)] at hy
    exact hEll.trans_le hy.1
  have hX (x y : ℝ) : (z x y).re=x := by simp [z,Complex.mul_re]
  have hIm (x y : ℝ) : (z x y).im=y := by simp [z,Complex.mul_im]
  have hD₂m : Measurable (deriv (deriv f)) := by
    have hf' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    exact hf'.continuous_deriv_one.measurable
  have hF := differentiableOn_deformedShiftT2NearAxisSolved u hu ht.le hf.continuous.measurable
    hD₂m hD hEll.le hFlatNear s
  have hBoth (w : ℂ) (hx : w.re ∈ [[a,b]]) (hy : |w.im| ∈ [[ell,h]]) :
      w ∈ S ∧ ‖F w‖ ≤ K*deformedShiftT2OuterHeightEnvelope N t A |w.im| := by
    have hw := hY _ hy
    have hSt := hStab w hx hy
    refine ⟨⟨abs_pos.mp hw,norm_pos_iff.mp (hc₀.trans_le hSt)⟩,?_⟩
    have h := norm_deformedShiftT2NearAxisSolved_le hn u hu ht.le hf.continuous.measurable hD₂m hD hEll.le
      hFlatNear s (abs_pos.mp hw) (by positivity : 0 < |w.im| + t/(2*A)) hc₀ hC hSt
      (hWard w hx hy) (hMoment w hx hy)
    refine h.trans_eq ?_
    unfold K deformedShiftT2OuterHeightEnvelope D₂ N
    ring
  have hPos (x : ℝ) (hx : x ∈ [[a,b]]) (y : ℝ) (hy : y ∈ [[ell,h]]) :
      z x y ∈ S ∧ ‖F (z x y)‖ ≤ K*deformedShiftT2OuterHeightEnvelope N t A y := by
    have hEq : |(z x y).im|=y := by rw [hIm,abs_of_pos (hY y hy)]
    simpa only [hEq] using hBoth (z x y) (by rwa [hX]) (by rwa [hEq])
  have hNeg (x : ℝ) (hx : x ∈ [[a,b]]) (y : ℝ) (hy : y ∈ [[ell,h]]) :
      z x (-y) ∈ S ∧ ‖F (z x (-y))‖ ≤ K*deformedShiftT2OuterHeightEnvelope N t A y := by
    have hEq : |(z x (-y)).im|=y := by rw [hIm,abs_neg,abs_of_pos (hY y hy)]
    simpa only [hEq] using hBoth (z x (-y)) (by rwa [hX]) (by rwa [hEq])
  have hUpper := norm_integral_deformedShiftT2_outer_positive_contour_le (F:=F) hf hχ hab hEll hEllT hTh
    hN ht hA hK hB ha hb hFlat hFlat' hL hS (fun x hx y hy => (hPos x hx y hy).1) hF
    (fun x hx y hy => (hPos x hx y hy).2)
  have hLower := norm_integral_deformedShiftT2_outer_negative_contour_le (F:=F) hf hχ hEven hab hEll hEllT hTh
    hN ht hA hK hB ha hb hFlat hFlat' hL hS (fun x hx y hy => (hNeg x hx y hy).1) hF
    (fun x hx y hy => (hNeg x hx y hy).2)
  refine (norm_add_le _ _).trans ((add_le_add hUpper hLower).trans_eq ?_)
  have hRoot : N*Real.sqrt (t/N)=Real.sqrt (N*t) := by
    rw [Real.sqrt_div ht.le,Real.sqrt_mul hN.le]
    field_simp [(Real.sqrt_pos.mpr hN).ne']
    exact (Real.sq_sqrt hN.le).symm
  calc
    _ = (16*C*M/c₀)*B*ell*D₂*(N*Real.sqrt (t/N))*(10*A+4+Real.log (h/t)) := by unfold K; ring
    _ = _ := by rw [hRoot]

end LevyProbe
