module

public import Gaussian.CauchyScaleEnvelope
public import Gaussian.MarkedCompoundPoisson

/-! Cauchy envelopes for Poisson averages of positive convolution powers. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat

namespace LevyProbe

private theorem conv_mono_real {a b c d : Measure ℝ} [SFinite d]
    (hab : a ≤ b) (hcd : c ≤ d) : a ∗ c ≤ b ∗ d := by
  unfold Measure.conv
  exact Measure.map_mono (Measure.prod_mono hab hcd) (by fun_prop)

private theorem realJumpConvolutionPower_le_cauchy {jump : Measure ℝ} {cutoff bound : ℝ≥0}
    (hJump : jump ≤ bound • cauchyMeasure 0 cutoff) (n : ℕ) :
    realJumpConvolutionPower jump n ≤ bound^n • cauchyMeasure 0 ((n : ℝ≥0) * cutoff) := by
  induction n with
  | zero => simp [realJumpConvolutionPower]
  | succ n ih =>
    rw [realJumpConvolutionPower, pow_succ, Nat.cast_succ, add_mul, one_mul]
    refine (conv_mono_real ih hJump).trans_eq ?_
    change ((↑(bound^n) : ℝ≥0∞) • cauchyMeasure 0 ((n : ℝ≥0)*cutoff)) ∗
        ((bound : ℝ≥0∞) • cauchyMeasure 0 cutoff) =
      ((↑(bound^n * bound) : ℝ≥0∞) • cauchyMeasure 0 ((n : ℝ≥0)*cutoff+cutoff))
    rw [Measure.conv_smul_left, Measure.conv_smul_right, cauchyMeasure_zero_conv, smul_smul,
      ENNReal.coe_mul]

private theorem continuous_cauchyPDFReal {scale : ℝ≥0} (hs : 0 < scale) :
    Continuous (cauchyPDFReal 0 scale) := by
  rw [← iteratedDeriv_zero (f := cauchyPDFReal 0 scale)]
  exact continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_iteratedDeriv_cauchyPDFReal hs 0 x).continuousAt

private theorem integrable_cauchyPDFReal_translate {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsFiniteMeasure μ] {p : A → ℝ} (hp : Measurable p)
    {scale : ℝ≥0} (hs : 0 < scale) (x : ℝ) :
    Integrable (fun y => cauchyPDFReal 0 scale (x - p y)) μ := by
  refine (integrable_const (Real.pi⁻¹ * (scale : ℝ)⁻¹)).mono'
    ((continuous_cauchyPDFReal hs).measurable.comp (measurable_const.sub hp)).aestronglyMeasurable ?_
  filter_upwards with y
  simpa only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, one_mul,
    Real.norm_eq_abs] using abs_iteratedDeriv_cauchyPDFReal_le_uniform hs 0 (x - p y)

private theorem integral_cauchyPDFReal_jumpPower_le {jump : Measure ℝ} {cutoff bound scale : ℝ≥0}
    (hJump : jump ≤ bound • cauchyMeasure 0 cutoff) (hs : 0 < scale) (n : ℕ) (x : ℝ) :
    (∫ y, cauchyPDFReal 0 scale (x-y) ∂(realJumpConvolutionPower jump n)) ≤
      (bound : ℝ)^n * (1 + (n : ℝ) * ((cutoff : ℝ) / (scale : ℝ))) * cauchyPDFReal 0 scale x := by
  let outer := bound^n • cauchyMeasure 0 ((n : ℝ≥0)*cutoff)
  have hOuter : realJumpConvolutionPower jump n ≤ outer :=
    realJumpConvolutionPower_le_cauchy hJump n
  let _ : IsFiniteMeasure outer := by dsimp [outer]; infer_instance
  have hNonneg : 0 ≤ᵐ[outer] (fun y : ℝ => cauchyPDFReal 0 scale (x-y)) :=
    ae_of_all _ fun y => (cauchyPDF_pos 0 hs.ne' (x-y)).le
  refine (integral_mono_measure hOuter hNonneg (integrable_cauchyPDFReal_translate measurable_id hs x)).trans ?_
  dsimp [outer]
  rw [integral_smul_nnreal_measure, integral_cauchyPDFReal_sub_cauchyMeasure hs]
  have hScale : 0 < (scale : ℝ) := hs
  have hRatio : (↑(scale + (n : ℝ≥0)*cutoff) : ℝ) / (scale : ℝ) =
      1 + (n : ℝ)*((cutoff : ℝ)/(scale : ℝ)) := by
    push_cast
    rw [add_div, div_self hScale.ne']
    ring
  calc
    _ ≤ (bound : ℝ)^n * (((↑(scale+(n : ℝ≥0)*cutoff) : ℝ) / (scale : ℝ)) * cauchyPDFReal 0 scale x) := by
      change ((↑(bound^n) : ℝ) * cauchyPDFReal 0 (scale+(n : ℝ≥0)*cutoff) x) ≤ _
      rw [NNReal.coe_pow]
      exact mul_le_mul_of_nonneg_left
        (cauchyPDFReal_zero_le_scale_ratio hs (le_add_of_nonneg_right bot_le) x) (by positivity)
    _ = _ := by rw [hRatio, mul_assoc]

private theorem poisson_cauchyEnvelope_hasSum (rate bound : ℝ≥0) (ratio : ℝ) :
    HasSum (fun n : ℕ => (poissonMeasure rate {n}).toReal * (bound : ℝ)^n * (1 + (n : ℝ)*ratio))
      (Real.exp ((rate : ℝ) * ((bound : ℝ) - 1)) * (1 + (rate : ℝ) * (bound : ℝ) * ratio)) := by
  let a : ℝ := (rate : ℝ) * (bound : ℝ)
  have hExp : HasSum (fun n : ℕ => a^n / (n.factorial : ℝ)) (Real.exp a) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp a
  have hShift : HasSum (fun n : ℕ => ((n+1 : ℕ) : ℝ) * a^(n+1) / ((n+1).factorial : ℝ))
      (a * Real.exp a) := by
    refine (hExp.mul_left a).congr_fun ?_
    intro n
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hFact : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hSucc : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hFact, hSucc]
  have hMoment : HasSum (fun n : ℕ => (n : ℝ) * a^n / (n.factorial : ℝ)) (a * Real.exp a) := by
    simpa only [Nat.cast_zero, zero_mul, zero_div, zero_add] using
      hShift.zero_add (f := fun n : ℕ => (n : ℝ) * a^n / (n.factorial : ℝ))
  have h := (hExp.add (hMoment.mul_left ratio)).mul_left (Real.exp (-(rate : ℝ)))
  have hVal : Real.exp (-(rate : ℝ)) * (Real.exp a + ratio * (a * Real.exp a)) =
      Real.exp ((rate : ℝ) * ((bound : ℝ)-1)) * (1 + (rate : ℝ) * (bound : ℝ) * ratio) := by
    calc
      _ = (Real.exp (-(rate : ℝ)) * Real.exp a) * (1 + a*ratio) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; dsimp [a]; ring
  rw [hVal] at h
  refine h.congr_fun ?_
  intro n
  rw [← measureReal_def, poissonMeasure_real_singleton]
  dsimp [a]
  rw [mul_pow]
  ring

/-- `universalityperturbation2`: averaging a Cauchy profile over the compound
Poisson displacement costs an explicit bounded factor in the regime
`rate * cutoff / scale = O(1)`. -/
theorem integral_cauchyPDFReal_markedCompoundPoisson_le {jump : Measure ℝ}
    [IsProbabilityMeasure jump] {cutoff bound scale : ℝ≥0} (rate : ℝ≥0)
    (hJump : jump ≤ bound • cauchyMeasure 0 cutoff) (hs : 0 < scale) (x : ℝ) :
    (∫ y : ℕ × ℝ, cauchyPDFReal 0 scale (x-y.2) ∂(realCompoundPoissonMarkedMeasure rate jump)) ≤
      Real.exp ((rate : ℝ)*((bound : ℝ)-1)) *
        (1 + (rate : ℝ)*(bound : ℝ)*((cutoff : ℝ)/(scale : ℝ))) * cauchyPDFReal 0 scale x := by
  let f (y : ℕ × ℝ) := cauchyPDFReal 0 scale (x-y.2)
  have hMeas : StronglyMeasurable f :=
    ((continuous_cauchyPDFReal hs).measurable.comp (measurable_const.sub measurable_snd)).stronglyMeasurable
  have hInt : Integrable f (realCompoundPoissonMarkedMeasure rate jump) :=
    integrable_cauchyPDFReal_translate measurable_snd hs x
  have hLeft := hasSum_integral_realCompoundPoissonMarkedMeasure rate jump hMeas hInt
  have hRight := (poisson_cauchyEnvelope_hasSum rate bound ((cutoff : ℝ)/(scale : ℝ))).mul_right
    (cauchyPDFReal 0 scale x)
  change (∫ y, f y ∂(realCompoundPoissonMarkedMeasure rate jump)) ≤ _
  rw [← hLeft.tsum_eq, ← hRight.tsum_eq]
  refine hLeft.summable.tsum_le_tsum ?_ hRight.summable
  intro n
  simp only [smul_eq_mul]
  calc
    _ ≤ (poissonMeasure rate {n}).toReal *
        ((bound : ℝ)^n * (1 + (n : ℝ) * ((cutoff : ℝ) / (scale : ℝ))) * cauchyPDFReal 0 scale x) :=
      mul_le_mul_of_nonneg_left (integral_cauchyPDFReal_jumpPower_le hJump hs n x)
        ENNReal.toReal_nonneg
    _ = _ := by ring

end LevyProbe
