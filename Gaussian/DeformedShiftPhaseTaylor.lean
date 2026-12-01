module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The scalar Taylor estimates for the deleted-minor exponential phase. -/

@[expose] public section

noncomputable section

open Set
open scoped Interval

namespace LevyProbe

private theorem hasDerivAt_exp_real_mul_I (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp ((y : ℂ)*Complex.I))
      (Complex.exp ((x : ℂ)*Complex.I)*Complex.I) x := by
  have hCast : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)
  simpa only [one_mul] using (hCast.mul_const Complex.I).cexp

/-- The real exponential phase is unit Lipschitz globally. -/
theorem norm_exp_real_mul_I_sub_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ)*Complex.I) - Complex.exp ((y : ℂ)*Complex.I)‖ ≤ |x-y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℝ => Complex.exp ((z : ℂ)*Complex.I))
    (f' := fun z : ℝ => Complex.exp ((z : ℂ)*Complex.I)*Complex.I)
    (C := 1) (s := univ) (fun z _ => (hasDerivAt_exp_real_mul_I z).hasDerivWithinAt)
    (fun z _ => by rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul])
    convex_univ (mem_univ y) (mem_univ x)
  simpa only [one_mul, Real.norm_eq_abs] using h

/-- The linear Taylor remainder of the real phase is quadratic for every
real increment. The constant is independent of the center and frequency. -/
theorem norm_exp_real_mul_I_sub_one_sub_linear_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ)*Complex.I) - 1 - (x : ℂ)*Complex.I‖ ≤ x^2 := by
  let F (y : ℝ) := Complex.exp ((y : ℂ)*Complex.I) - 1 - (y : ℂ)*Complex.I
  let D (y : ℝ) := (Complex.exp ((y : ℂ)*Complex.I)-1)*Complex.I
  have hD (y : ℝ) : HasDerivAt F (D y) y := by
    have hCast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)
    have h := ((hasDerivAt_exp_real_mul_I y).sub_const 1).fun_sub (hCast.mul_const Complex.I)
    simpa only [F,D,one_mul,sub_mul] using h
  have hB (y : ℝ) (hy : y ∈ [[(0:ℝ),x]]) : ‖D y‖ ≤ |x| := by
    dsimp only [D]
    rw [norm_mul, Complex.norm_I, mul_one]
    have h := norm_exp_real_mul_I_sub_le y 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero] at h
    refine h.trans ?_
    rcases le_total (0:ℝ) x with hx | hx
    · rw [uIcc_of_le hx] at hy
      rw [abs_of_nonneg hy.1, abs_of_nonneg hx]
      exact hy.2
    · rw [uIcc_of_ge hx] at hy
      rw [abs_of_nonpos hy.2, abs_of_nonpos hx]
      exact neg_le_neg hy.1
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hD y).hasDerivWithinAt) hB (convex_uIcc (𝕜 := ℝ) 0 x)
    left_mem_uIcc right_mem_uIcc
  simpa only [F, Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self, sub_zero,
    Real.norm_eq_abs, ← pow_two, sq_abs] using h

/-- Changing from the minor-centered phase to the full-centered phase has
a linear term and a uniformly quadratic remainder. -/
theorem norm_exp_shiftPhase_sub_base_sub_linear_le (s x y : ℝ) :
    ‖Complex.exp ((s*x : ℝ)*Complex.I) - Complex.exp ((s*y : ℝ)*Complex.I) -
      ((s*(x-y) : ℝ)*Complex.I)*Complex.exp ((s*y : ℝ)*Complex.I)‖ ≤ s^2*(x-y)^2 := by
  let b := Complex.exp ((s*y : ℝ)*Complex.I)
  let Δ := s*(x-y)
  have h : Complex.exp ((s*x : ℝ)*Complex.I) = Complex.exp ((Δ : ℂ)*Complex.I)*b := by
    rw [← Complex.exp_add]
    congr 1
    dsimp only [Δ]
    push_cast
    ring
  rw [h]
  change ‖Complex.exp ((Δ : ℂ)*Complex.I)*b-b-((Δ : ℂ)*Complex.I)*b‖ ≤ _
  rw [show Complex.exp ((Δ : ℂ)*Complex.I)*b-b-((Δ : ℂ)*Complex.I)*b =
    (Complex.exp ((Δ : ℂ)*Complex.I)-1-(Δ : ℂ)*Complex.I)*b by ring,
    norm_mul, show ‖b‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one, ← mul_pow]
  exact norm_exp_real_mul_I_sub_one_sub_linear_le Δ

end LevyProbe
