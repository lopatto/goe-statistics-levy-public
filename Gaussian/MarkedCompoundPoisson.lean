module

public import Gaussian.CompoundPoissonMeasure
public import Gaussian.CauchyWeightedSmoothing
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Compound Poisson laws which retain the jump count. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat

namespace LevyProbe

/-- `universalityperturbation2`: the joint law of the Poisson jump count
and the sum of the corresponding independent real jumps. -/
def realCompoundPoissonMarkedMeasure (rate : ℝ≥0) (jump : Measure ℝ) : Measure (ℕ × ℝ) :=
  Measure.sum fun n =>
    (poissonMeasure rate {n}) • (realJumpConvolutionPower jump n).map (fun x => (n, x))

theorem snd_realCompoundPoissonMarkedMeasure (rate : ℝ≥0) (jump : Measure ℝ) :
    (realCompoundPoissonMarkedMeasure rate jump).snd = realCompoundPoissonMeasure rate jump := by
  rw [realCompoundPoissonMarkedMeasure, Measure.snd_sum, realCompoundPoissonMeasure]
  congr 1
  funext n
  rw [Measure.snd, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_map measurable_snd (by fun_prop)]
  simp [Function.comp_def]

instance realCompoundPoissonMarkedMeasure_isProbability (rate : ℝ≥0) (jump : Measure ℝ)
    [IsProbabilityMeasure jump] : IsProbabilityMeasure (realCompoundPoissonMarkedMeasure rate jump) where
  measure_univ := by
    rw [← Measure.snd_univ, snd_realCompoundPoissonMarkedMeasure, measure_univ]

theorem hasSum_integral_realCompoundPoissonMarkedMeasure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rate : ℝ≥0) (jump : Measure ℝ) {F : ℕ × ℝ → E}
    (hMeas : StronglyMeasurable F) (hInt : Integrable F (realCompoundPoissonMarkedMeasure rate jump)) :
    HasSum (fun n => (poissonMeasure rate {n}).toReal •
      ∫ x, F (n,x) ∂(realJumpConvolutionPower jump n))
      (∫ x, F x ∂(realCompoundPoissonMarkedMeasure rate jump)) := by
  rw [realCompoundPoissonMarkedMeasure] at hInt ⊢
  refine (hasSum_integral_measure hInt).congr_fun ?_
  intro n
  rw [integral_smul_measure, integral_map (by fun_prop) hMeas.aestronglyMeasurable]

theorem integral_realCompoundPoissonMarkedMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rate : ℝ≥0) (jump : Measure ℝ) {F : ℕ × ℝ → E}
    (hMeas : StronglyMeasurable F) (hInt : Integrable F (realCompoundPoissonMarkedMeasure rate jump)) :
    (∫ x, F x ∂(realCompoundPoissonMarkedMeasure rate jump)) =
      ∑' n, (poissonMeasure rate {n}).toReal • ∫ x, F (n,x) ∂(realJumpConvolutionPower jump n) :=
  (hasSum_integral_realCompoundPoissonMarkedMeasure rate jump hMeas hInt).tsum_eq.symm

/-- `universalityperturbation2`: the sign used to invert the compound Poisson
multiplier multiplies each odd-count outcome by `-1`. -/
def alternatingCountWeight (y : ℕ × ℝ) : ℝ := (-1 : ℝ)^y.1

@[fun_prop]
theorem measurable_alternatingCountWeight : Measurable alternatingCountWeight :=
  (measurable_of_countable (fun n : ℕ => (-1 : ℝ)^n)).comp measurable_fst

theorem abs_alternatingCountWeight (y : ℕ × ℝ) : |alternatingCountWeight y| = 1 := by
  simp [alternatingCountWeight, abs_pow]

/-- `universalityperturbation2`: the alternating signed transform of a
compound Poisson law, with the jump count retained in the integration. -/
theorem weightedCharacteristicTransform_alternatingCount (rate : ℝ≥0) (jump : Measure ℝ)
    [IsProbabilityMeasure jump] (t : ℝ) :
    weightedCharacteristicTransform (realCompoundPoissonMarkedMeasure rate jump)
      Prod.snd alternatingCountWeight t =
        Complex.exp (-(rate : ℂ) - (rate : ℂ) * charFun jump t) := by
  let μ := realCompoundPoissonMarkedMeasure rate jump
  let F (y : ℕ × ℝ) := (alternatingCountWeight y : ℂ) * Complex.exp ((t : ℂ) * y.2 * Complex.I)
  have hMeas : Measurable F := by
    dsimp [F]
    fun_prop
  have hInt : Integrable F μ := by
    refine (integrable_const (1 : ℝ) (μ := μ)).mono' hMeas.aestronglyMeasurable ?_
    filter_upwards with y
    dsimp [F]
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_alternatingCountWeight]
  change (∫ y, F y ∂μ) = _
  rw [integral_realCompoundPoissonMarkedMeasure rate jump hMeas.stronglyMeasurable hInt]
  simp only [F, alternatingCountWeight]
  simp_rw [integral_const_mul, ← charFun_apply_real, charFun_realJumpConvolutionPower,
    ← measureReal_def, poissonMeasure_real_singleton, Complex.real_smul]
  calc
    _ = ∑' n, (Real.exp (-(rate : ℝ)) : ℂ) * (((-(rate : ℂ)) * charFun jump t)^n / n !) := by
      congr with n
      push_cast
      rw [show -(rate : ℂ) = (-1) * (rate : ℂ) by ring]
      simp only [mul_pow]
      ring
    _ = (Real.exp (-(rate : ℝ)) : ℂ) * ∑' n, ((-(rate : ℂ)) * charFun jump t)^n / n ! :=
      tsum_mul_left
    _ = (Real.exp (-(rate : ℝ)) : ℂ) * Complex.exp ((-(rate : ℂ)) * charFun jump t) := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((-(rate : ℂ)) * charFun jump t)).tsum_eq,
        Complex.exp_eq_exp_ℂ]
    _ = _ := by rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring

end LevyProbe
