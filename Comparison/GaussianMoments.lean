module

public import Comparison.GaussianParts
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! Centered Gaussian even moments used in the replacement remainder. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Nat

namespace LevyProbe

/-- All integer powers of a Gaussian coordinate are integrable. -/
theorem integrable_gaussianReal_pow (m : ℝ) (v : NNReal) (j : ℕ) :
    Integrable (fun t : ℝ => t ^ j) (gaussianReal m v) := by
  have h : MemLp (id : ℝ → ℝ) (j : ℝ≥0∞) (gaussianReal m v) :=
    memLp_id_gaussianReal' _ (by simp)
  exact h.integrable_norm_pow'.mono' (by fun_prop)
    (Filter.Eventually.of_forall fun t => by simp [norm_pow])

/-- The even moment of a centered Gaussian has the exact double-factorial
coefficient. This includes the point mass at variance zero. -/
theorem integral_gaussianReal_pow_even (v : NNReal) (r : ℕ) :
    (∫ t : ℝ, t ^ (2*r) ∂(gaussianReal 0 v)) = ((2*r-1)‼ : ℝ) * (v : ℝ)^r := by
  by_cases hv : v = 0
  · subst v
    rw [gaussianReal_zero_var, integral_dirac]
    cases r <;> simp
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ (2*r+1))
        ((2*(r:ℝ)+1)*t^(2*r)) t := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.add_sub_cancel] using
        hasDerivAt_pow (2*r+1) t
    have hInt : Integrable (fun t : ℝ => t * t ^ (2*r+1)) (gaussianReal 0 v) := by
      simpa only [← pow_succ', show 2*r+1+1 = 2*(r+1) by omega] using
        integrable_gaussianReal_pow 0 v (2*(r+1))
    have h := integral_mul_gaussianReal_eq_variance_mul_integral_derivative hv hpow
      (integrable_gaussianReal_pow 0 v (2*r+1))
      ((integrable_gaussianReal_pow 0 v (2*r)).const_mul (2*(r:ℝ)+1)) hInt
    simp_rw [← pow_succ', show 2*r+1+1 = 2*(r+1) by omega, integral_const_mul, ih] at h
    rw [h, pow_succ]
    have hdf : (2 * (r + 1) - 1)‼ = (2*r+1) * (2*r-1)‼ := by
      rw [show 2*(r+1)-1 = 2*r+1 by omega, Nat.doubleFactorial_add_one]
    rw [hdf]
    push_cast
    ring

end LevyProbe
