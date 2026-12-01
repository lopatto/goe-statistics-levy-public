module

public import Gaussian.DeformedShiftT1ContourBalance
public import Gaussian.DeformedShiftT1SolvedBound
public import Gaussian.DeformedShiftDeletionReflection
import Mathlib.Tactic.Ring

/-! The two nonreal T1 contours use opposite characteristic frequencies. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ComplexConjugate ContDiff Interval

namespace LevyProbe

/-- The actual lower T1 contour at frequency (s) is the conjugate
of the upper contour at frequency (-s). -/
theorem integral_deformedShiftT1_lower_eq_conj_upper
    {n : ℕ} (u : UpperEntries n) (time s : ℝ) {f χ : ℝ → ℝ}
    (hf : Measurable f) (hEven : ∀ y, χ (-y) = χ y)
    {a b ell h : ℝ} (hab : a ≤ b) (hEll : 0 < ell) (hEllh : ell ≤ h) :
    (∫ y in (-h)..(-ell), ∫ x in a..b, helfferDbarTwice f χ x y *
      deformedShiftT1SolvedResidual u time f s ((x:ℂ)+(y:ℂ)*Complex.I)) =
    conj (∫ y in ell..h, ∫ x in a..b, helfferDbarTwice f χ x y *
      deformedShiftT1SolvedResidual u time f (-s) ((x:ℂ)+(y:ℂ)*Complex.I)) := by
  let V (σ x y : ℝ) := helfferDbarTwice f χ x y*
    deformedShiftT1SolvedResidual u time f σ ((x:ℂ)+(y:ℂ)*Complex.I)
  change (∫ y in (-h)..(-ell), ∫ x in a..b, V s x y) =
    conj (∫ y in ell..h, ∫ x in a..b, V (-s) x y)
  have hNeg := intervalIntegral.integral_comp_neg
    (a := ell) (b := h) (f := fun y : ℝ => ∫ x in a..b, V s x y)
  rw [← hNeg]
  have hConj {p q : ℝ} (hpq : p ≤ q) (g : ℝ → ℂ) :
      (∫ t in p..q, conj (g t)) = conj (∫ t in p..q, g t) := by
    simp only [intervalIntegral.integral_of_le hpq]
    exact integral_conj
  rw [← hConj hEllh]
  apply intervalIntegral.integral_congr
  intro y hy
  have hy₀ : y ≠ 0 := by
    rw [uIcc_of_le hEllh] at hy
    exact (hEll.trans_le hy.1).ne'
  change (∫ x in a..b, V s x (-y)) = conj (∫ x in a..b, V (-s) x y)
  rw [← hConj hab]
  apply intervalIntegral.integral_congr
  intro x _
  let z := (x:ℂ)+(y:ℂ)*Complex.I
  have hz : z.im ≠ 0 := by simpa [z,Complex.mul_im] using hy₀
  have hcz : (x:ℂ)+((-y:ℝ):ℂ)*Complex.I = conj z := by
    simp only [z,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
    ring
  change helfferDbarTwice f χ x (-y)*deformedShiftT1SolvedResidual u time f s
      ((x:ℂ)+((-y:ℝ):ℂ)*Complex.I) =
    conj (helfferDbarTwice f χ x y*deformedShiftT1SolvedResidual u time f (-s) z)
  rw [hcz,helfferDbarTwice_conj_height hEven,deformedShiftT1SolvedResidual_conj u time hf s hz,map_mul]

/-- The full nonreal T1 residual has twice the positive contour bound.
The pointwise majorants apply at both signs of the frequency. -/
theorem norm_integral_deformedShiftT1_paired_contour_le
    {n : ℕ} (u : UpperEntries n) (time s : ℝ) {f χ : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ) (hEven : ∀ y, χ (-y) = χ y)
    {a b ell q h N B C₁ C₂ C₃ : ℝ} (hab : a ≤ b) (hEll : 0 < ell) (hEllQ : ell ≤ q) (hQh : q ≤ h)
    (hN : 0 < N) (hB : 0 ≤ B) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (ha : deriv f a = 0) (hb : deriv f b = 0)
    (hFlat : ∀ y ∈ [[ell,h]], χ y = 1) (hFlat' : ∀ y ∈ [[ell,h]], deriv χ y = 0)
    (hL₁ : (∫ x in a..b, |deriv f x|) ≤ B)
    (hL₂ : (∫ x in a..b, |deriv (deriv f) x|) ≤ B/q)
    {S : Set ℂ} (hS : IsOpen S)
    (hRect : ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]], (x : ℂ)+(y : ℂ)*Complex.I ∈ S)
    (hHol : ∀ σ ∈ ({s,-s} : Set ℝ), DifferentiableOn ℂ (deformedShiftT1SolvedResidual u time f σ) S)
    (hPoint : ∀ σ ∈ ({s,-s} : Set ℝ), ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]],
      ‖deformedShiftT1SolvedResidual u time f σ ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
        C₁/Real.sqrt (N*y^3)+C₂/(N*y^2)+C₃/(y*Real.sqrt (N*q))) :
    let V (σ x y : ℝ) := helfferDbarTwice f χ x y *
      deformedShiftT1SolvedResidual u time f σ ((x:ℂ)+(y:ℂ)*Complex.I)
    ‖(∫ y in ell..h, ∫ x in a..b, V s x y)+(∫ y in (-h)..(-ell), ∫ x in a..b, V s x y)‖ ≤
      2*B*(6*C₁/Real.sqrt (N*q)+(Real.log (q/ell)+3)*C₂/(N*q)+(Real.log (h/q)+3)*C₃/Real.sqrt (N*q)) := by
  intro V
  let C := B*(6*C₁/Real.sqrt (N*q)+(Real.log (q/ell)+3)*C₂/(N*q)+(Real.log (h/q)+3)*C₃/Real.sqrt (N*q))
  have hPlus (σ : ℝ) (hσ : σ ∈ ({s,-s} : Set ℝ)) :
      ‖∫ y in ell..h, ∫ x in a..b, V σ x y‖ ≤ C :=
    norm_integral_deformedShiftT1_positive_contour_le hf hχ hab hEll hEllQ hQh
      hN hB hC₁ hC₂ hC₃ ha hb hFlat hFlat' hL₁ hL₂ hS hRect (hHol σ hσ) (hPoint σ hσ)
  have hReflect : (∫ y in (-h)..(-ell), ∫ x in a..b, V s x y) =
      conj (∫ y in ell..h, ∫ x in a..b, V (-s) x y) :=
    integral_deformedShiftT1_lower_eq_conj_upper u time s hf.continuous.measurable hEven hab hEll (hEllQ.trans hQh)
  rw [hReflect]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_conj]
  exact (add_le_add (hPlus s (by simp)) (hPlus (-s) (by simp))).trans_eq (by unfold C; ring)

end LevyProbe
