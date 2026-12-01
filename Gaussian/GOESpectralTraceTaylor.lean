module

public import Gaussian.GOESpectralTraceLinearization
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Taylor

/-! A quadratic Taylor bound for a real spectral trace, including repeated eigenvalues. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators ContDiff Matrix

namespace LevyProbe

/-- The first-order Taylor remainder of a \(C^2\) real test is bounded by its
uniform second derivative times one half of the squared displacement. -/
theorem abs_scalar_firstOrderTaylorRemainder_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {C : ℝ} (hC : ∀ x, |deriv (deriv f) x| ≤ C) (a b : ℝ) :
    |f b - f a - deriv f a * (b - a)| ≤ (C / 2) * (b - a)^2 := by
  by_cases hab : a = b
  · simp [hab]
  obtain ⟨c, _, hR⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hab
    (hf.contDiffOn : ContDiffOn ℝ (1 + 1) f (uIcc a b))
  have hd : derivWithin f (uIcc a b) a = deriv f a :=
    ((hf.differentiable (by norm_num) a).hasDerivAt.hasDerivWithinAt).derivWithin
      ((uniqueDiffOn_uIcc hab) a left_mem_uIcc)
  have hTaylor : taylorWithinEval f 1 (uIcc a b) a b = f a + deriv f a * (b - a) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ]
    norm_num [iteratedDerivWithin_one, hd, smul_eq_mul, mul_comm]
  rw [hTaylor] at hR
  have h₂ : iteratedDeriv 2 f c = deriv (deriv f) c := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hEq : f b - f a - deriv f a * (b - a) =
      deriv (deriv f) c * (b - a)^2 / 2 := by
    norm_num [Nat.factorial, h₂] at hR
    linarith only [hR]
  rw [hEq, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (b - a)),
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  calc
    _ ≤ C * (b - a)^2 / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hC c) (sq_nonneg _)) (by norm_num)
    _ = _ := by ring

/-- The real spectral trace Taylor remainder is bounded by the sum of squared
entry differences. The proof does not assume simple spectra. -/
theorem abs_shiftSpectralStatistic_sub_linearization_le {n : ℕ}
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {C : ℝ}
    (hC : ∀ x, |deriv (deriv f) x| ≤ C) (x y : UpperEntries n) :
    |shiftSpectralStatistic f y - shiftSpectralStatistic f x -
      (Matrix.trace (realSymmetricSpectralMultiplier x
        (fun i => Complex.ofReal (deriv f (eigenvalue x i))) *
        (complexifiedMatrix y - complexifiedMatrix x))).re| ≤
      (C / 2) * ∑ i, ∑ j, (symmetricFill y i j - symmetricFill x i j)^2 := by
  let P := eigenbasisOverlapSquare x y
  let X := eigenvalue x
  let Y := eigenvalue y
  let r (i j : Fin n) := f (Y j) - f (X i) - deriv f (X i) * (Y j - X i)
  rw [shiftSpectralStatistic_sub_linearization_eq_overlap]
  change |∑ i, ∑ j, r i j * P i j| ≤ _
  calc
    _ ≤ ∑ i, ∑ j, ((C/2) * (Y j - X i)^2) * P i j := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      have hP : 0 ≤ P i j := eigenbasisOverlapSquare_nonneg x y i j
      rw [abs_mul, abs_of_nonneg hP]
      exact mul_le_mul_of_nonneg_right (abs_scalar_firstOrderTaylorRemainder_le hf hC (X i) (Y j)) hP
    _ = (C / 2) * ∑ i, ∑ j, (Y j - X i)^2 * P i j := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = _ := by rw [sum_eigenvalue_gap_sq_mul_overlap_eq_sum_matrixDifference_sq]

end LevyProbe
