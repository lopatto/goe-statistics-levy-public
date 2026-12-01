module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Inheriting exponential decay by finite differences. -/

@[expose] public section

noncomputable section

open Set
open scoped NNReal

namespace LevyProbe

private theorem abs_deriv_le_difference_quotient_add {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {M : ℝ≥0} (hM : ∀ z, |iteratedDeriv 2 f z| ≤ (M : ℝ))
    {x y : ℝ} (hxy : x ≠ y) :
    |deriv f x| ≤ |f y - f x| / |y - x| + (M : ℝ) * |y - x| := by
  have hDiff : Differentiable ℝ f := hf.differentiable (by decide)
  have hLipschitz : LipschitzWith M (deriv f) :=
    lipschitzWith_of_nnNorm_deriv_le hf.differentiable_deriv_two (fun z ↦ by
      change ‖deriv (deriv f) z‖ ≤ (M : ℝ)
      rw [Real.norm_eq_abs]
      simpa only [show (2 : ℕ) = 0+1+1 by decide, iteratedDeriv_succ, iteratedDeriv_zero] using hM z)
  obtain ⟨z, hz, hSlope⟩ := exists_deriv_eq_slope f (min_lt_max.mpr hxy)
    hDiff.continuous.continuousOn hDiff.differentiableOn
  have hzDist : |x - z| ≤ |y - x| := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr hz.1.le), abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [hz.2]
    · rw [min_eq_right h, max_eq_left h] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.2.le), abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [hz.1]
  have hDerivDiff : |deriv f x - deriv f z| ≤ (M : ℝ) * |y - x| := by
    have h := hLipschitz.dist_le_mul x z
    rw [dist_eq_norm, Real.norm_eq_abs, dist_eq_norm, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left hzDist M.coe_nonneg)
  have hSlopeAbs : |deriv f z| = |f y - f x| / |y - x| := by
    rw [hSlope, abs_div]
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, abs_sub_comm (f x) (f y), abs_sub_comm x y]
  calc
    _ = |(deriv f x - deriv f z) + deriv f z| := by ring_nf
    _ ≤ |deriv f x - deriv f z| + |deriv f z| := abs_add_le _ _
    _ ≤ _ := by
      rw [hSlopeAbs, add_comm (|f y - f x| / |y - x|)]
      exact add_le_add_left hDerivDiff _

/-- A globally bounded second derivative controls the finite difference taken
along the ray from the origin. When the function decays exponentially, choosing
an exponentially small increment gives the derivative a doubled decay width. -/
theorem abs_deriv_le_exp_tail_of_second_deriv_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {width C : ℝ} (hWidth : 0 < width) (hC : 0 ≤ C)
    {M : ℝ≥0} (hValue : ∀ x, |f x| ≤ C * Real.exp (-|x| / width))
    (hSecond : ∀ x, |iteratedDeriv 2 f x| ≤ (M : ℝ)) (x : ℝ) :
    |deriv f x| ≤ (2*C/width + width*(M : ℝ)) * Real.exp (-|x| / (2*width)) := by
  let q := Real.exp (-|x| / (2*width))
  let step := width*q
  let y := if 0 ≤ x then x + step else x - step
  have hQ : 0 < q := Real.exp_pos _
  have hStep : 0 < step := mul_pos hWidth hQ
  have hAbsDist : |y-x| = step := by
    dsimp only [y]
    split
    · rw [show x + step - x = step by ring, abs_of_pos hStep]
    · rw [show x - step - x = -step by ring, abs_neg, abs_of_pos hStep]
  have hxy : x ≠ y := by
    intro h
    rw [h, sub_self, abs_zero] at hAbsDist
    linarith only [hStep, hAbsDist]
  have hAbsY : |x| ≤ |y| := by
    dsimp only [y]
    split_ifs with hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (add_nonneg hx hStep.le)]
      linarith only [hStep]
    · have hx' := le_of_not_ge hx
      rw [abs_of_nonpos hx', abs_of_nonpos (sub_nonpos.mpr (hx'.trans hStep.le))]
      linarith only [hStep]
  have hExp : Real.exp (-|x| / width) = q^2 := by
    dsimp only [q]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hDiff : |f y-f x| ≤ 2*C*q^2 := calc
    _ = |f y + -f x| := by rw [sub_eq_add_neg]
    _ ≤ |f y| + |-f x| := abs_add_le _ _
    _ = |f y| + |f x| := by rw [abs_neg]
    _ ≤ C * Real.exp (-|y| / width) + C * Real.exp (-|x| / width) :=
      add_le_add (hValue y) (hValue x)
    _ ≤ C * Real.exp (-|x| / width) + C * Real.exp (-|x| / width) := by gcongr
    _ = _ := by rw [hExp]; ring
  have hDeriv := abs_deriv_le_difference_quotient_add hf hSecond hxy
  rw [hAbsDist] at hDeriv
  refine hDeriv.trans ?_
  change |f y-f x|/(width*q) + (M : ℝ)*(width*q) ≤
    (2*C/width + width*(M : ℝ))*q
  calc
    _ ≤ (2*C*q^2)/(width*q) + (M : ℝ)*(width*q) :=
      add_le_add_left (div_le_div_of_nonneg_right hDiff hStep.le) _
    _ = _ := by field_simp [hWidth.ne', hQ.ne']

/-- Prefactors in the successive exponential derivative estimates. The `k`th
derivative uses width `2^k * width` and the global bound on derivative `k+2`. -/
def exponentialDerivativeTailConstant (width C : ℝ) (M : ℕ → ℝ≥0) : ℕ → ℝ
  | 0 => C
  | k + 1 =>
    2 * exponentialDerivativeTailConstant width C M k / (2^k * width) +
      (2^k * width) * (M (k+2) : ℝ)

private theorem exponentialDerivativeTailConstant_nonneg {width C : ℝ} (hWidth : 0 < width)
    (hC : 0 ≤ C) (M : ℕ → ℝ≥0) (k : ℕ) :
    0 ≤ exponentialDerivativeTailConstant width C M k := by
  induction k with
  | zero => exact hC
  | succ k hk =>
    rw [exponentialDerivativeTailConstant]
    positivity

/-- A smooth function with globally bounded derivatives and an exponential
zeroth-order bound has exponential tails for every spatial derivative. -/
theorem abs_iteratedDeriv_le_exp_tail {f : ℝ → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    {width C : ℝ} (hWidth : 0 < width) (hC : 0 ≤ C)
    {M : ℕ → ℝ≥0} (hValue : ∀ x, |f x| ≤ C * Real.exp (-|x| / width))
    (hGlobal : ∀ k x, |iteratedDeriv k f x| ≤ (M k : ℝ)) (k : ℕ) (x : ℝ) :
    |iteratedDeriv k f x| ≤
      exponentialDerivativeTailConstant width C M k * Real.exp (-|x| / (2^k * width)) := by
  induction k generalizing x with
  | zero => simpa [exponentialDerivativeTailConstant] using hValue x
  | succ k hk =>
    have hSmooth : ContDiff ℝ 2 (iteratedDeriv k f) := by
      rw [iteratedDeriv_eq_iterate]
      exact ContDiff.iterate_deriv' 2 k (hf.of_le (by simp))
    have hWidthK : 0 < (2 : ℝ)^k * width := by positivity
    have hCK := exponentialDerivativeTailConstant_nonneg hWidth hC M k
    have hSecond (y : ℝ) : |iteratedDeriv 2 (iteratedDeriv k f) y| ≤ (M (k+2) : ℝ) := by
      simpa only [show (2 : ℕ) = 0+1+1 by decide, iteratedDeriv_succ, iteratedDeriv_zero] using
        hGlobal (k+2) y
    have hNext := abs_deriv_le_exp_tail_of_second_deriv_le hSmooth hWidthK hCK hk hSecond x
    rw [iteratedDeriv_succ, exponentialDerivativeTailConstant]
    rw [show (2 : ℝ)^(k+1)*width = 2*(2^k*width) by rw [pow_succ]; ring]
    exact hNext

end LevyProbe
