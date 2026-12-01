module

public import Gaussian.CompoundPoissonMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Exact exponential moments of the finite Poisson jump law. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

namespace LevyProbe

private theorem measurable_jumpExponential (q : ℝ) :
    Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (q * z))) := by fun_prop

theorem lintegral_exp_realJumpConvolutionPower (jump : Measure ℝ) [IsProbabilityMeasure jump]
    (n : ℕ) (q : ℝ) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (q * z)) ∂(realJumpConvolutionPower jump n)) =
      (∫⁻ z, ENNReal.ofReal (Real.exp (q * z)) ∂jump) ^ n := by
  induction n with
  | zero => simp [realJumpConvolutionPower]
  | succ n ih =>
    rw [realJumpConvolutionPower, Measure.lintegral_conv (measurable_jumpExponential q)]
    simp_rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _),
      lintegral_const_mul _ (measurable_jumpExponential q)]
    rw [lintegral_mul_const _ (measurable_jumpExponential q), ih, pow_succ]

/-- `universalityperturbation2`: finite-jump exponential moments are the
Poisson exponential of the single-jump moment. The nonnegative integral
form allows direct use with the exponential tail bound. -/
theorem lintegral_exp_realCompoundPoissonMeasure
    (rate : ℝ≥0) (jump : Measure ℝ) [IsProbabilityMeasure jump] (q : ℝ)
    {moment : ℝ} (hMomentNonneg : 0 ≤ moment)
    (hMoment : (∫⁻ z, ENNReal.ofReal (Real.exp (q * z)) ∂jump) = ENNReal.ofReal moment) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (q * z)) ∂(realCompoundPoissonMeasure rate jump)) =
      ENNReal.ofReal (Real.exp ((rate : ℝ) * (moment - 1))) := by
  have hSeries : HasSum (fun n => Real.exp (-(rate : ℝ)) * ((rate : ℝ) * moment)^n / n !)
      (Real.exp ((rate : ℝ) * (moment - 1))) := by
    convert (NormedSpace.expSeries_div_hasSum_exp ((rate : ℝ) * moment)).mul_left
      (Real.exp (-(rate : ℝ))) using 1
    · funext n
      ring
    · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
      congr 1
      ring
  rw [realCompoundPoissonMeasure, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_exp_realJumpConvolutionPower, hMoment,
    poissonMeasure_singleton, smul_eq_mul]
  calc
    _ = ∑' n, ENNReal.ofReal (Real.exp (-(rate : ℝ)) * ((rate : ℝ) * moment)^n / n !) := by
      apply tsum_congr
      intro n
      rw [← ENNReal.ofReal_pow hMomentNonneg, ← ENNReal.ofReal_mul (by positivity), mul_pow]
      congr 1
      ring
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hSeries.summable, hSeries.tsum_eq]

end LevyProbe
