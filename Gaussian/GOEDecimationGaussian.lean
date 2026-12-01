module

public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Gaussian-weighted polynomial antiderivatives for the GOE decimation integral. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped Topology BigOperators

namespace LevyProbe

/-- The scalar GOE oscillator weight. -/
def decimationGaussian (x : ℝ) : ℝ := Real.exp (-(1 / 2) * x ^ 2)

/-- A monic probabilists' Hermite polynomial multiplied by the GOE oscillator weight. -/
def decimationHermiteGaussian (j : ℕ) (x : ℝ) : ℝ := aeval x (hermite j) * decimationGaussian x

private theorem hasDerivAt_decimationGaussian (x : ℝ) :
    HasDerivAt decimationGaussian (-x * decimationGaussian x) x := by
  have h : HasDerivAt decimationGaussian
      (Real.exp (-(1 / 2) * x ^ 2) * (-(1 / 2) * ((2 : ℝ) * x ^ (2 - 1)))) x :=
    ((hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))).exp
  convert h using 1
  norm_num [decimationGaussian]
  ring

/-- Successive weighted Hermite functions are negative derivatives. -/
theorem hasDerivAt_decimationHermiteGaussian (j : ℕ) (x : ℝ) :
    HasDerivAt (decimationHermiteGaussian j) (-decimationHermiteGaussian (j + 1) x) x := by
  have h := ((hermite j).hasDerivAt_aeval x).mul (hasDerivAt_decimationGaussian x)
  have h' : HasDerivAt (decimationHermiteGaussian j)
      (aeval x (derivative (hermite j)) * decimationGaussian x +
        aeval x (hermite j) * (-x * decimationGaussian x)) x := h
  convert h' using 1
  simp only [decimationHermiteGaussian, Polynomial.hermite_succ, map_sub,
    map_mul, Polynomial.aeval_X]
  ring

private theorem integrable_eval_mul_decimationGaussian (p : Polynomial ℝ) :
    Integrable (fun x => p.eval x * decimationGaussian x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    exact (hp.add hq).congr (ae_of_all _ fun x => by simp [eval_add, add_mul])
  | monomial k a =>
    have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : 0 < (1 / 2 : ℝ))
      (show (-1 : ℝ) < (k : ℝ) from (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    simpa only [decimationGaussian, Polynomial.eval_monomial, Real.rpow_natCast, mul_assoc] using h.const_mul a

private theorem tendsto_eval_mul_decimationGaussian (p : Polynomial ℝ) :
    Tendsto (fun x => p.eval x * decimationGaussian x) (cocompact ℝ) (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add, add_mul, add_zero] using hp.add hq
  | monomial k a =>
    have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by norm_num : 0 < (1 / 2 : ℝ)) (k : ℝ)).const_mul |a|
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs, Polynomial.eval_monomial, abs_mul, abs_pow, decimationGaussian,
      abs_of_nonneg (Real.exp_nonneg _), Real.rpow_natCast, mul_assoc, mul_zero] using h

private theorem decimationHermiteGaussian_eq_map_eval (j : ℕ) :
    decimationHermiteGaussian j = fun x =>
      ((hermite j).map (Int.castRingHom ℝ)).eval x * decimationGaussian x := by
  funext x
  simp [decimationHermiteGaussian, Polynomial.eval_map, Polynomial.aeval_def]

/-- Gaussian-weighted Hermite polynomials are integrable on the real line. -/
theorem integrable_decimationHermiteGaussian (j : ℕ) : Integrable (decimationHermiteGaussian j) := by
  rw [decimationHermiteGaussian_eq_map_eval]
  exact integrable_eval_mul_decimationGaussian _

private theorem tendsto_decimationHermiteGaussian (j : ℕ) :
    Tendsto (decimationHermiteGaussian j) (cocompact ℝ) (𝓝 0) := by
  rw [decimationHermiteGaussian_eq_map_eval]
  exact tendsto_eval_mul_decimationGaussian _

/-- The exact prefix integral of each positive-degree weighted Hermite mode. -/
theorem integral_decimationHermiteGaussian_Iic_succ (j : ℕ) (x : ℝ) :
    (∫ t in Iic x, decimationHermiteGaussian (j + 1) t) = -decimationHermiteGaussian j x := by
  have hDeriv (t : ℝ) : HasDerivAt (-decimationHermiteGaussian j)
      (decimationHermiteGaussian (j + 1) t) t := by
    simpa only [neg_neg] using (hasDerivAt_decimationHermiteGaussian j t).neg
  have hBot := ((tendsto_decimationHermiteGaussian j).mono_left atBot_le_cocompact).neg
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := x) (fun t _ => hDeriv t)
    (integrable_decimationHermiteGaussian (j+1)).integrableOn hBot
  simpa only [Pi.neg_apply, neg_zero, sub_zero] using h

/-- Every positive-degree weighted Hermite mode has zero integral. -/
theorem integral_decimationHermiteGaussian_succ (j : ℕ) :
    (∫ x, decimationHermiteGaussian (j + 1) x) = 0 := by
  have hDeriv (t : ℝ) : HasDerivAt (-decimationHermiteGaussian j)
      (decimationHermiteGaussian (j + 1) t) t := by
    simpa only [neg_neg] using (hasDerivAt_decimationHermiteGaussian j t).neg
  have hBot := ((tendsto_decimationHermiteGaussian j).mono_left atBot_le_cocompact).neg
  have hTop := ((tendsto_decimationHermiteGaussian j).mono_left atTop_le_cocompact).neg
  have h := integral_of_hasDerivAt_of_tendsto hDeriv (integrable_decimationHermiteGaussian (j + 1)) hBot hTop
  simpa using h

/-- The degree-zero integral is the scalar Gaussian normalization. -/
theorem integral_decimationHermiteGaussian_zero :
    (∫ x, decimationHermiteGaussian 0 x) = Real.sqrt (2 * Real.pi) := by
  simp only [decimationHermiteGaussian, Polynomial.hermite_zero, map_one, one_mul]
  rw [show (∫ x, decimationGaussian x) = Real.sqrt (Real.pi / (1 / 2)) from integral_gaussian _]
  congr 1
  ring

end LevyProbe
