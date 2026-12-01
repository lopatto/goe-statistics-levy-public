module

public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The probability measure of a finite number of independent jumps with Poisson count. -/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

namespace LevyProbe

/-- `universalityperturbation2`: the real jump law convolved with itself
a prescribed number of times, with a zero jump for the empty convolution. -/
def realJumpConvolutionPower (jump : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => realJumpConvolutionPower jump n ∗ jump

instance realJumpConvolutionPower_isProbabilityMeasure (jump : Measure ℝ)
    [IsProbabilityMeasure jump] (n : ℕ) : IsProbabilityMeasure (realJumpConvolutionPower jump n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac (0 : ℝ)))
  | succ n ih =>
    let := ih
    exact inferInstanceAs
      (IsProbabilityMeasure (realJumpConvolutionPower jump n ∗ jump))

/-- `universalityperturbation2`: mix the convolution powers using the
Poisson probabilities. -/
def realCompoundPoissonMeasure (rate : ℝ≥0) (jump : Measure ℝ) : Measure ℝ :=
  Measure.sum fun n => (poissonMeasure rate {n}) • realJumpConvolutionPower jump n

instance realCompoundPoissonMeasure_isProbabilityMeasure (rate : ℝ≥0) (jump : Measure ℝ)
    [IsProbabilityMeasure jump] : IsProbabilityMeasure (realCompoundPoissonMeasure rate jump) := by
  constructor
  rw [realCompoundPoissonMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, poissonMeasure_singleton]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (hasSum_one_poissonMeasure rate).summable, (hasSum_one_poissonMeasure rate).tsum_eq, ENNReal.ofReal_one]

theorem charFun_realJumpConvolutionPower (jump : Measure ℝ) [IsProbabilityMeasure jump]
    (n : ℕ) (frequency : ℝ) :
    charFun (realJumpConvolutionPower jump n) frequency = charFun jump frequency ^ n := by
  induction n with
  | zero => simp [realJumpConvolutionPower, charFun_dirac]
  | succ n ih => rw [realJumpConvolutionPower, charFun_conv, ih, pow_succ]

/-- `universalityperturbation2`: the exact characteristic exponent of a
real compound-Poisson law. The law will approximate the cutoff Cauchy
semigroup when jumps below a second cutoff are excluded. -/
theorem charFun_realCompoundPoissonMeasure (rate : ℝ≥0) (jump : Measure ℝ)
    [IsProbabilityMeasure jump] (frequency : ℝ) :
    charFun (realCompoundPoissonMeasure rate jump) frequency =
      Complex.exp ((rate : ℂ) * (charFun jump frequency - 1)) := by
  have hInt : Integrable (fun x : ℝ => Complex.exp ((frequency : ℂ) * x * Complex.I))
      (realCompoundPoissonMeasure rate jump) :=
    (integrable_const (1 : ℝ)).mono (by fun_prop) (Filter.Eventually.of_forall fun x => by
      simp only [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, norm_one, le_refl])
  rw [charFun_apply_real, realCompoundPoissonMeasure,
    integral_sum_measure (show Integrable _ (realCompoundPoissonMeasure rate jump) from hInt)]
  simp_rw [integral_smul_measure, ← charFun_apply_real, charFun_realJumpConvolutionPower,
    ← measureReal_def, poissonMeasure_real_singleton, Complex.real_smul]
  calc
    _ = ∑' n, (Real.exp (-(rate : ℝ)) : ℂ) * ((rate * charFun jump frequency)^n / n !) := by
      congr with n
      push_cast
      rw [mul_pow]
      ring
    _ = (Real.exp (-(rate : ℝ)) : ℂ) * ∑' n, (rate * charFun jump frequency)^n / n ! :=
      tsum_mul_left
    _ = (Real.exp (-(rate : ℝ)) : ℂ) * Complex.exp (rate * charFun jump frequency) := by
      rw [(NormedSpace.expSeries_div_hasSum_exp (rate * charFun jump frequency)).tsum_eq,
        Complex.exp_eq_exp_ℂ]
    _ = _ := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring

/-- `universalityperturbation2`: the contribution from the event with no
jumps is explicitly retained as a lower measure bound. -/
theorem realCompoundPoissonMeasure_ge_zero_jump (rate : ℝ≥0) (jump : Measure ℝ) :
    ENNReal.ofReal (Real.exp (-(rate : ℝ))) • Measure.dirac 0 ≤
      realCompoundPoissonMeasure rate jump := by
  simpa [realCompoundPoissonMeasure, realJumpConvolutionPower, poissonMeasure_singleton] using
    (Measure.le_sum (fun n => (poissonMeasure rate {n}) • realJumpConvolutionPower jump n) 0)

end LevyProbe
