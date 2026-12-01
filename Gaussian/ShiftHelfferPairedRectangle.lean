module

public import Gaussian.ShiftJointHolomorphicInnerContour
public import Gaussian.DeformedShiftDeletionReflection
import Mathlib.Tactic.Ring

/-! Reflection of exact rectangular Helffer–Sjöstrand integrals. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ComplexConjugate ContDiff Interval

namespace LevyProbe

/-- The exact rectangular integral, with the first variable of the
weight integrated on the horizontal interval. -/
def helfferDbarTwiceRectangleIntegral (f χ : ℝ → ℝ) (a b ell h : ℝ) (F : ℂ → ℂ) : ℂ :=
  ∫ y in ell..h, ∫ x in a..b, helfferDbarTwice f χ x y*F ((x:ℂ)+(y:ℂ)*Complex.I)

/-- The two nonreal rectangles with heights of opposite signs. -/
def helfferDbarTwiceTwoSignIntegral (f χ : ℝ → ℝ) (a b ell h : ℝ) (F : ℂ → ℂ) : ℂ :=
  helfferDbarTwiceRectangleIntegral f χ a b ell h F+
    helfferDbarTwiceRectangleIntegral f χ a b (-h) (-ell) F

/-- Conjugating the contour height and kernel sends one signed
rectangle to the conjugate rectangle of opposite height. -/
theorem helfferDbarTwiceRectangleIntegral_lower_eq_conj_upper
    {f χ : ℝ → ℝ} (hEven : ∀ y, χ (-y) = χ y) {a b ell h : ℝ}
    (hab : a ≤ b) (hEll : 0 < ell) (hEllh : ell ≤ h) {F G : ℂ → ℂ}
    (hReflect : ∀ z : ℂ, z.im ≠ 0 → F (conj z) = conj (G z)) :
    helfferDbarTwiceRectangleIntegral f χ a b (-h) (-ell) F =
      conj (helfferDbarTwiceRectangleIntegral f χ a b ell h G) := by
  let V (g : ℂ → ℂ) (x y : ℝ) := helfferDbarTwice f χ x y*g ((x:ℂ)+(y:ℂ)*Complex.I)
  change (∫ y in (-h)..(-ell), ∫ x in a..b,V F x y) = conj (∫ y in ell..h, ∫ x in a..b,V G x y)
  have hNeg := intervalIntegral.integral_comp_neg (a := ell) (b := h)
    (f := fun y : ℝ => ∫ x in a..b,V F x y)
  rw [← hNeg]
  have hConj {p q : ℝ} (hpq : p ≤ q) (g : ℝ → ℂ) :
      (∫ v in p..q,conj (g v)) = conj (∫ v in p..q,g v) := by
    simp only [intervalIntegral.integral_of_le hpq]
    exact integral_conj
  rw [← hConj hEllh]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hEllh] at hy
  change (∫ x in a..b,V F x (-y)) = conj (∫ x in a..b,V G x y)
  rw [← hConj hab]
  apply intervalIntegral.integral_congr
  intro x _
  let z := (x:ℂ)+(y:ℂ)*Complex.I
  have hz : z.im ≠ 0 := by simpa [z,Complex.mul_im] using (hEll.trans_le hy.1).ne'
  have hcz : (x:ℂ)+((-y:ℝ):ℂ)*Complex.I = conj z := by
    simp only [z,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
    ring
  change helfferDbarTwice f χ x (-y)*F ((x:ℂ)+((-y:ℝ):ℂ)*Complex.I) =
    conj (helfferDbarTwice f χ x y*G z)
  rw [hcz,helfferDbarTwice_conj_height hEven,hReflect z hz,map_mul]

/-- The two signed contours respect kernel conjugation and keep both
rectangles in the resulting integral. -/
theorem helfferDbarTwiceTwoSignIntegral_eq_conj_of_reflection
    {f χ : ℝ → ℝ} (hEven : ∀ y, χ (-y) = χ y) {a b ell h : ℝ}
    (hab : a ≤ b) (hEll : 0 < ell) (hEllh : ell ≤ h) {F G : ℂ → ℂ}
    (hReflect : ∀ z : ℂ, z.im ≠ 0 → F (conj z) = conj (G z)) :
    helfferDbarTwiceTwoSignIntegral f χ a b ell h F =
      conj (helfferDbarTwiceTwoSignIntegral f χ a b ell h G) := by
  have hRev (z : ℂ) (hz : z.im ≠ 0) : G (conj z) = conj (F z) := by
    have h := congrArg (starRingEnd ℂ) (hReflect (conj z) (by simpa using hz))
    simpa only [Complex.conj_conj] using h.symm
  have hLow := helfferDbarTwiceRectangleIntegral_lower_eq_conj_upper (f := f) hEven hab hEll hEllh hReflect
  have hUp := congrArg (starRingEnd ℂ)
    (helfferDbarTwiceRectangleIntegral_lower_eq_conj_upper (f := f) hEven hab hEll hEllh hRev)
  rw [Complex.conj_conj] at hUp
  unfold helfferDbarTwiceTwoSignIntegral
  rw [hLow,← hUp,map_add,add_comm]

/-- Joint holomorphy passes to the exact pair of inner rectangles. -/
theorem differentiableOn_helfferDbarTwiceTwoSignIntegral_of_joint
    {U : Set ℂ} (hU : IsOpen U) {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b ell h : ℝ} (hab : a ≤ b) (hEll : 0 < ell) (hEllh : ell ≤ h)
    {F : ℂ → ℂ → ℂ}
    (hF : DifferentiableOn ℂ (fun p : ℂ × ℂ => F p.1 p.2) (U ×ˢ {v : ℂ | v.im ≠ 0})) :
    DifferentiableOn ℂ (fun z => helfferDbarTwiceTwoSignIntegral f χ a b ell h (F z)) U :=
  differentiableOn_integral_interval_helfferDbarTwice_mul_two_signs_of_joint hU hf hχ hab hEll hEllh hF

end LevyProbe
