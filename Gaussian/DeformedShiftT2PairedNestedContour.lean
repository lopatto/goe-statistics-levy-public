module

public import Gaussian.ShiftHelfferPairedRectangle
public import Gaussian.DeformedShiftT2OuterContourBalance
import Mathlib.Tactic.Ring

/-! The outer Ward estimate for the exact pair of inner and outer contours. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped ComplexConjugate ContDiff Interval

namespace LevyProbe

/-- With inner and outer rectangles on both sides of the real axis,
reflecting the outer spectral variable exchanges the two inner
rectangles and reverses the phase. -/
theorem helfferDbarTwiceTwoSignIntegral_outer_conj
    {f χ : ℝ → ℝ} (hEven : ∀ y, χ (-y) = χ y) {a b ell h s : ℝ}
    (hab : a ≤ b) (hEll : 0 < ell) (hEllh : ell ≤ h)
    {F : ℝ → ℂ → ℂ → ℂ}
    (hReflect : ∀ r z v, z.im ≠ 0 → v.im ≠ 0 → F r (conj z) (conj v) = conj (F (-r) z v))
    {z : ℂ} (hz : z.im ≠ 0) :
    helfferDbarTwiceTwoSignIntegral f χ a b ell h (F s (conj z)) =
      conj (helfferDbarTwiceTwoSignIntegral f χ a b ell h (F (-s) z)) :=
  helfferDbarTwiceTwoSignIntegral_eq_conj_of_reflection hEven hab hEll hEllh
    (fun v hv => hReflect s z v hz hv)

/-- Apply the outer Ward estimate to the exact two signed inner
integrals. Joint holomorphy ensures that the outer integration by
parts acts on this signed sum. Reflection controls the lower outer
rectangle by the upper one at the opposite frequency. -/
theorem norm_integral_deformedShiftT2_paired_nested_contour_le
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ) (hEven : ∀ y, χ (-y) = χ y)
    {a b ell h aᵢ bᵢ ellᵢ hᵢ N t A B C s : ℝ} (hab : a ≤ b) (hEll : 0 < ell)
    (hEllT : ell ≤ t) (hTh : t ≤ h) (hN : 0 < N) (ht : 0 < t) (hA : 0 < A)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (ha : deriv f a = 0) (hb : deriv f b = 0)
    (hFlat : ∀ y ∈ [[ell,h]], χ y = 1) (hFlat' : ∀ y ∈ [[ell,h]], deriv χ y = 0)
    (hL : (∫ x in a..b, |deriv f x|) ≤ B)
    {fᵢ χᵢ : ℝ → ℝ} (hfᵢ : ContDiff ℝ 2 fᵢ) (hχᵢ : ContDiff ℝ 1 χᵢ)
    (hEvenᵢ : ∀ y, χᵢ (-y) = χᵢ y) (habᵢ : aᵢ ≤ bᵢ) (hEllᵢ : 0 < ellᵢ) (hEllhᵢ : ellᵢ ≤ hᵢ)
    {S : Set ℂ} (hS : IsOpen S)
    (hRect : ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]], (x : ℂ)+(y : ℂ)*Complex.I ∈ S)
    {F : ℝ → ℂ → ℂ → ℂ}
    (hHol : ∀ r ∈ ({s,-s} : Set ℝ), DifferentiableOn ℂ (fun p : ℂ × ℂ => F r p.1 p.2)
      (S ×ˢ {v : ℂ | v.im ≠ 0}))
    (hReflect : ∀ r z v, z.im ≠ 0 → v.im ≠ 0 → F r (conj z) (conj v) = conj (F (-r) z v)) :
    let H (r : ℝ) (z : ℂ) := helfferDbarTwiceTwoSignIntegral fᵢ χᵢ aᵢ bᵢ ellᵢ hᵢ (F r z)
    (∀ r ∈ ({s,-s} : Set ℝ), ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]],
      ‖H r ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ C*deformedShiftT2OuterHeightEnvelope N t A y) →
    ‖helfferDbarTwiceTwoSignIntegral f χ a b ell h (H s)‖ ≤
      2*B*C*Real.sqrt (t/N)*(10*A+4+Real.log (h/t)) := by
  intro H hPoint
  have hPlus (r : ℝ) (hr : r ∈ ({s,-s} : Set ℝ)) :
      ‖helfferDbarTwiceRectangleIntegral f χ a b ell h (H r)‖ ≤
        B*C*Real.sqrt (t/N)*(10*A+4+Real.log (h/t)) :=
    norm_integral_deformedShiftT2_outer_positive_contour_le hf hχ hab hEll hEllT hTh hN ht hA hC hB
      ha hb hFlat hFlat' hL hS hRect
      (differentiableOn_helfferDbarTwiceTwoSignIntegral_of_joint hS hfᵢ hχᵢ habᵢ hEllᵢ hEllhᵢ (hHol r hr))
      (hPoint r hr)
  have hLow : helfferDbarTwiceRectangleIntegral f χ a b (-h) (-ell) (H s) =
      conj (helfferDbarTwiceRectangleIntegral f χ a b ell h (H (-s))) :=
    helfferDbarTwiceRectangleIntegral_lower_eq_conj_upper hEven hab hEll (hEllT.trans hTh)
      (fun _ hz => helfferDbarTwiceTwoSignIntegral_outer_conj hEvenᵢ habᵢ hEllᵢ hEllhᵢ hReflect hz)
  unfold helfferDbarTwiceTwoSignIntegral
  rw [hLow]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_conj]
  exact (add_le_add (hPlus s (by simp)) (hPlus (-s) (by simp))).trans_eq (by ring)

end LevyProbe
