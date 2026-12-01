module

public import Gaussian.CauchyFourier
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.RealDeriv

/-! Exact differential and convolution identities for the centered Cauchy kernel. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the centered Cauchy measures have the
convolution semigroup law in their scale parameter. -/
theorem cauchyMeasure_zero_conv (a b : ℝ≥0) :
    cauchyMeasure 0 a ∗ cauchyMeasure 0 b = cauchyMeasure 0 (a + b) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv, charFun_cauchyMeasure_zero, charFun_cauchyMeasure_zero,
    charFun_cauchyMeasure_zero, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private def cauchyPole (scale : ℝ) (z : ℂ) : ℂ := z - (scale : ℂ) * Complex.I

private theorem cauchyPole_im (scale x : ℝ) : (cauchyPole scale x).im = -scale := by
  simp [cauchyPole, Complex.mul_im]

private theorem cauchyPole_ne_zero {scale : ℝ} (hs : 0 < scale) (x : ℝ) :
    cauchyPole scale x ≠ 0 := by
  intro h
  have H := congrArg Complex.im h
  rw [cauchyPole_im, Complex.zero_im, neg_eq_zero] at H
  exact hs.ne' H

private def cauchyPoleDeriv (scale : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (-1)^n * (n.factorial : ℂ) * (cauchyPole scale z) ^ (-((n + 1 : ℕ) : ℤ))

private theorem hasDerivAt_cauchyPoleDeriv {scale : ℝ} (hs : 0 < scale) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => cauchyPoleDeriv scale n y) (cauchyPoleDeriv scale (n+1) x) x := by
  have hPole : HasDerivAt (cauchyPole scale) 1 (x : ℂ) :=
    (hasDerivAt_id (x : ℂ)).sub_const _
  have hZPow := (hasDerivAt_zpow (-((n + 1 : ℕ) : ℤ)) (cauchyPole scale x)
    (Or.inl (cauchyPole_ne_zero hs x))).comp (x : ℂ) hPole
  have h := (hZPow.const_mul ((-1)^n * (n.factorial : ℂ))).comp_ofReal
  convert h using 1
  · rfl
  · simp only [cauchyPoleDeriv, mul_one, Nat.factorial_succ, pow_succ, Nat.cast_mul,
      Int.cast_neg, Nat.cast_add, Nat.cast_one]
    rw [show -((n : ℤ) + 1 + 1) = -((n : ℤ) + 1) - 1 by ring]
    push_cast
    ring

private theorem cauchyPole_norm_sq (scale x : ℝ) :
    ‖cauchyPole scale x‖ ^ 2 = x^2 + scale^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, cauchyPole_im]
  have hre : (cauchyPole scale x).re = x := by simp [cauchyPole, Complex.mul_re]
  rw [hre]
  ring

private theorem hasDerivAt_cauchyPolePDF {scale : ℝ} (hs : 0 < scale) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.pi⁻¹ * (cauchyPoleDeriv scale n y).im)
      (Real.pi⁻¹ * (cauchyPoleDeriv scale (n+1) x).im) x := by
  have h := hasDerivAt_cauchyPoleDeriv hs n x
  have him : HasDerivAt (fun y : ℝ => (cauchyPoleDeriv scale n y).im)
      (cauchyPoleDeriv scale (n+1) x).im x := by
    simpa [Function.comp_def, Complex.imCLM_apply] using
      (Complex.imCLM.hasFDerivAt.comp x h.hasFDerivAt).hasDerivAt
  exact him.const_mul Real.pi⁻¹

private theorem iteratedDeriv_cauchyPDFReal_formula {scale : ℝ≥0} (hs : 0 < scale) (n : ℕ) :
    iteratedDeriv n (cauchyPDFReal 0 scale) =
      fun x : ℝ => Real.pi⁻¹ * (cauchyPoleDeriv scale n x).im := by
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    funext x
    rw [cauchyPDFReal_def, sub_zero]
    simp only [cauchyPoleDeriv, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
      zero_add, zpow_neg, zpow_one, Complex.inv_im, cauchyPole_im, neg_neg,
      Complex.normSq_eq_norm_sq, cauchyPole_norm_sq]
    ring
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (hasDerivAt_cauchyPolePDF (scale := (scale : ℝ)) hs n x).deriv

/-- `universalityperturbation2`: the Cauchy density has derivatives of every order. -/
theorem hasDerivAt_iteratedDeriv_cauchyPDFReal {scale : ℝ≥0} (hs : 0 < scale) (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n (cauchyPDFReal 0 scale))
      (iteratedDeriv (n+1) (cauchyPDFReal 0 scale) x) x := by
  rw [iteratedDeriv_cauchyPDFReal_formula hs n, iteratedDeriv_cauchyPDFReal_formula hs (n+1)]
  exact hasDerivAt_cauchyPolePDF (scale := (scale : ℝ)) hs n x

/-- `universalityperturbation2`: every spatial derivative of the classical
Cauchy kernel has a pointwise bound by the kernel itself, with the expected
power of the inverse scale. -/
theorem abs_iteratedDeriv_cauchyPDFReal_le {scale : ℝ≥0} (hs : 0 < scale) (k : ℕ) (x : ℝ) :
    |iteratedDeriv k (cauchyPDFReal 0 scale) x| ≤
      ((k.factorial : ℝ) / (scale : ℝ)^k) * cauchyPDFReal 0 scale x := by
  cases k with
  | zero =>
    simp [iteratedDeriv_zero, abs_of_nonneg (cauchyPDF_pos 0 hs.ne' x).le]
  | succ n =>
    let r := ‖cauchyPole (scale : ℝ) x‖
    have hS : 0 < (scale : ℝ) := hs
    have hγr : (scale : ℝ) ≤ r := by
      simpa [r, cauchyPole_im, abs_of_nonneg hS.le] using
        Complex.abs_im_le_norm (cauchyPole (scale : ℝ) x)
    have hr : 0 < r := hS.trans_le hγr
    have hSquare : r^2 = x^2 + (scale : ℝ)^2 := cauchyPole_norm_sq _ _
    have hInv : (r^n)⁻¹ ≤ ((scale : ℝ)^n)⁻¹ :=
      inv_anti₀ (pow_pos hS n) (pow_le_pow_left₀ hS.le hγr n)
    have hNorm : ‖cauchyPoleDeriv (scale : ℝ) (n+1) x‖ = ((n+1).factorial : ℝ) * (r^(n+1+1))⁻¹ := by
      simp only [cauchyPoleDeriv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast, zpow_neg, zpow_natCast, norm_inv, r]
    rw [iteratedDeriv_cauchyPDFReal_formula hs, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    calc
      _ ≤ Real.pi⁻¹ * ‖cauchyPoleDeriv (scale : ℝ) (n+1) x‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by positivity)
      _ = Real.pi⁻¹ * ((n+1).factorial : ℝ) * (r^2)⁻¹ * (r^n)⁻¹ := by
        rw [hNorm, show n + 1 + 1 = 2 + n by omega, pow_add, mul_inv_rev]
        ring
      _ ≤ Real.pi⁻¹ * ((n+1).factorial : ℝ) * (r^2)⁻¹ * ((scale : ℝ)^n)⁻¹ :=
        mul_le_mul_of_nonneg_left hInv (by positivity)
      _ = _ := by
        rw [cauchyPDFReal_def, sub_zero, ← hSquare, pow_succ (scale : ℝ) n]
        field_simp [hS.ne', (pow_pos hS n).ne', hr.ne']

/-- `universalityperturbation2`: a uniform bound on each derivative of
the classical Cauchy kernel, used to differentiate signed convolutions. -/
theorem abs_iteratedDeriv_cauchyPDFReal_le_uniform {scale : ℝ≥0} (hs : 0 < scale)
    (k : ℕ) (x : ℝ) :
    |iteratedDeriv k (cauchyPDFReal 0 scale) x| ≤
      ((k.factorial : ℝ) / (scale : ℝ)^k) * (Real.pi⁻¹ * (scale : ℝ)⁻¹) := by
  have hS : 0 < (scale : ℝ) := hs
  refine (abs_iteratedDeriv_cauchyPDFReal_le hs k x).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [cauchyPDFReal_def, sub_zero]
  calc
    _ ≤ Real.pi⁻¹ * (scale : ℝ) * ((scale : ℝ)^2)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (inv_le_inv₀ (by positivity) (by positivity)).2
      exact le_add_of_nonneg_left (sq_nonneg x)
    _ = _ := by field_simp

end LevyProbe
