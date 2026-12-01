module

public import Gaussian.DeformedShiftT2OuterContourBalance
public import Gaussian.DeformedShiftDeletionReflection
import Mathlib.Analysis.Calculus.Deriv.Star

/-! The outer contour estimate applies to both spectral signs using
the conjugate reflection of any holomorphic residual. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped Interval ComplexConjugate

namespace LevyProbe

theorem norm_integral_deformedShiftT2_outer_negative_contour_le
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ) (hEven : Function.Even χ)
    {a b ell h N t A B C : ℝ} (hab : a ≤ b) (hEll : 0 < ell)
    (hEllT : ell ≤ t) (hTh : t ≤ h) (hN : 0 < N) (ht : 0 < t) (hA : 0 < A)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (ha : deriv f a=0) (hb : deriv f b=0)
    (hFlat : ∀ y ∈ [[ell,h]], χ y=1) (hFlat' : ∀ y ∈ [[ell,h]], deriv χ y=0)
    (hL : (∫ x in a..b, |deriv f x|) ≤ B)
    {S : Set ℂ} (hS : IsOpen S)
    (hRect : ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]], (x:ℂ)+Complex.ofReal (-y)*Complex.I ∈ S)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F S)
    (hPoint : ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]], ‖F ((x:ℂ)+Complex.ofReal (-y)*Complex.I)‖ ≤
      C*deformedShiftT2OuterHeightEnvelope N t A y) :
    ‖∫ y in (-h)..(-ell), ∫ x in a..b, helfferDbarTwice f χ x y*F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      B*C*Real.sqrt (t/N)*(10*A+4+Real.log (h/t)) := by
  let G := conj ∘ F ∘ conj
  let T : Set ℂ := conj ⁻¹' S
  let z (x y : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
  have hZ (x y : ℝ) : z x (-y)=conj (z x y) := by
    unfold z
    simp only [Complex.ofReal_neg,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  have hT : IsOpen T := hS.preimage Complex.continuous_conj
  have hG : DifferentiableOn ℂ G T := by
    intro w hw
    have hD := ((hF (conj w) hw).differentiableAt (hS.mem_nhds hw)).hasDerivAt.conj_conj
    rw [Complex.conj_conj] at hD
    exact hD.differentiableAt.differentiableWithinAt
  have hRect' (x : ℝ) (hx : x ∈ [[a,b]]) (y : ℝ) (hy : y ∈ [[ell,h]]) : z x y ∈ T := by
    change conj (z x y) ∈ S
    rw [← hZ]
    exact hRect x hx y hy
  have hPoint' (x : ℝ) (hx : x ∈ [[a,b]]) (y : ℝ) (hy : y ∈ [[ell,h]]) :
      ‖G (z x y)‖ ≤ C*deformedShiftT2OuterHeightEnvelope N t A y := by
    change ‖conj (F (conj (z x y)))‖ ≤ _
    rw [Complex.norm_conj,← hZ]
    exact hPoint x hx y hy
  have hEq (x y : ℝ) : helfferDbarTwice f χ x (-y)*F (z x (-y)) =
      conj (helfferDbarTwice f χ x y*G (z x y)) := by
    rw [helfferDbarTwice_conj_height hEven,hZ,map_mul]
    simp only [G,Function.comp_apply,Complex.conj_conj]
  have hSwap : (∫ y in (-h)..(-ell), ∫ x in a..b, helfferDbarTwice f χ x y*F (z x y)) =
      conj (∫ y in ell..h, ∫ x in a..b, helfferDbarTwice f χ x y*G (z x y)) := by
    rw [← intervalIntegral.integral_comp_neg]
    simp_rw [hEq]
    simp only [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le (hEllT.trans hTh),integral_conj]
  change ‖∫ y in (-h)..(-ell), ∫ x in a..b, helfferDbarTwice f χ x y*F (z x y)‖ ≤ _
  rw [hSwap,Complex.norm_conj]
  exact norm_integral_deformedShiftT2_outer_positive_contour_le hf hχ hab hEll hEllT hTh
    hN ht hA hC hB ha hb hFlat hFlat' hL hT hRect' hG hPoint'

end LevyProbe
