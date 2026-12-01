module

public import Gaussian.CauchySpatialDerivatives
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Weighted Cauchy smoothing of a finite measure, including signed weights. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped FourierTransform NNReal Topology

namespace LevyProbe

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `universalityperturbation2`: the centered Cauchy density translated by
a measurable position and averaged with a real weight. -/
def cauchyWeightedDensity (μ : Measure Ω) (position weight : Ω → ℝ)
    (scale : ℝ≥0) (x : ℝ) : ℝ :=
  ∫ y, weight y * cauchyPDFReal 0 scale (x - position y) ∂μ

/-- `universalityperturbation2`: the characteristic transform with an additional real weight. -/
def weightedCharacteristicTransform (μ : Measure Ω) (position weight : Ω → ℝ)
    (t : ℝ) : ℂ :=
  ∫ y, (weight y : ℂ) * Complex.exp ((t : ℂ) * position y * Complex.I) ∂μ

private def cauchyFourierExp (scale : ℝ≥0) (ξ : ℝ) : ℂ :=
  (Real.exp (-(2 * Real.pi * (scale : ℝ)) * |ξ|) : ℂ)

/-- `universalityperturbation2`: weighted Cauchy smoothing equals the
Fourier integral of the weighted characteristic transform times the
Cauchy multiplier. No positivity of the weight is required. -/
theorem cauchyWeightedDensity_eq_fourier {μ : Measure Ω} [IsFiniteMeasure μ]
    {position weight : Ω → ℝ} (hPosition : Measurable position) (hWeight : Measurable weight)
    (hWeightBound : ∀ y, |weight y| ≤ 1) {scale : ℝ≥0} (hs : 0 < scale) (x : ℝ) :
    cauchyWeightedDensity μ position weight scale x =
      (𝓕 (fun ξ : ℝ => weightedCharacteristicTransform μ position weight (2 * Real.pi * ξ) *
        (Real.exp (-(2 * Real.pi * (scale : ℝ)) * |ξ|) : ℂ)) x).re := by
  let F (ξ : ℝ) (y : Ω) : ℂ :=
    (weight y : ℂ) * Complex.exp (↑(-2 * Real.pi * ξ * (x - position y)) * Complex.I) *
      cauchyFourierExp scale ξ
  have hI : (∫ ξ, cauchyFourierExp scale ξ) = (cauchyPDFReal 0 scale 0 : ℂ) := by
    simpa [Real.fourier_real_eq_integral_exp_smul, cauchyFourierExp] using
      fourier_exp_neg_abs_eq_cauchyPDFReal hs 0
  have hg : Integrable (cauchyFourierExp scale) :=
    Integrable.of_integral_ne_zero (by rw [hI]; exact_mod_cast (cauchyPDF_pos 0 hs.ne' 0).ne')
  have hProd : Integrable (Function.uncurry F) ((volume : Measure ℝ).prod μ) := by
    have hMeas : Measurable (Function.uncurry F) := by
      dsimp [Function.uncurry, F, cauchyFourierExp]
      fun_prop
    refine (hg.norm.mul_prod (integrable_const (1 : ℝ) (μ := μ))).mono'
      hMeas.aestronglyMeasurable ?_
    filter_upwards with z
    change ‖(weight z.2 : ℂ) * Complex.exp (↑(-2 * Real.pi * z.1 * (x - position z.2)) *
      Complex.I) * cauchyFourierExp scale z.1‖ ≤ ‖cauchyFourierExp scale z.1‖ * 1
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, mul_one, mul_one]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (hWeightBound z.2) (norm_nonneg (cauchyFourierExp scale z.1))
  have hFourier : 𝓕 (fun ξ : ℝ => weightedCharacteristicTransform μ position weight (2 * Real.pi * ξ) *
        cauchyFourierExp scale ξ) x =
      ∫ y, ((weight y * cauchyPDFReal 0 scale (x - position y) : ℝ) : ℂ) ∂μ := by
    calc
      _ = ∫ ξ, (∫ y, F ξ y ∂μ) := by
        rw [Real.fourier_real_eq_integral_exp_smul]
        apply integral_congr_ae
        filter_upwards with ξ
        simp only [smul_eq_mul, weightedCharacteristicTransform]
        rw [← integral_mul_const, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        have hPhase :
            Complex.exp (↑(-2 * Real.pi * ξ * x) * Complex.I) *
              Complex.exp (↑(2 * Real.pi * ξ) * position y * Complex.I) =
            Complex.exp (↑(-2 * Real.pi * ξ * (x - position y)) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        dsimp [F]
        rw [← hPhase]
        ring
      _ = ∫ y, (∫ ξ, F ξ y) ∂μ := integral_integral_swap hProd
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with y
        rw [Complex.ofReal_mul, ← fourier_exp_neg_abs_eq_cauchyPDFReal hs (x - position y),
          Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
        simp only [F, cauchyFourierExp, smul_eq_mul, mul_assoc]
  simpa only [cauchyWeightedDensity, integral_complex_ofReal, Complex.ofReal_re, cauchyFourierExp] using
    (congrArg Complex.re hFourier).symm

private def weightedCauchyDerivative (position weight : Ω → ℝ) (scale : ℝ≥0)
    (k : ℕ) (x : ℝ) (y : Ω) : ℝ :=
  weight y * iteratedDeriv k (cauchyPDFReal 0 scale) (x - position y)

private def uniformCauchyBound (scale : ℝ≥0) (k : ℕ) : ℝ :=
  (k.factorial : ℝ) / (scale : ℝ)^k * (Real.pi⁻¹ * (scale : ℝ)⁻¹)

private theorem weightedCauchyDerivative_measurable {position weight : Ω → ℝ}
    (hPosition : Measurable position) (hWeight : Measurable weight)
    {scale : ℝ≥0} (hs : 0 < scale) (k : ℕ) (x : ℝ) :
    Measurable (weightedCauchyDerivative position weight scale k x) := by
  have hd : Continuous (iteratedDeriv k (cauchyPDFReal 0 scale)) :=
    continuous_iff_continuousAt.mpr fun u =>
      (hasDerivAt_iteratedDeriv_cauchyPDFReal hs k u).continuousAt
  exact hWeight.mul (hd.measurable.comp (measurable_const.sub hPosition))

omit [MeasurableSpace Ω] in
private theorem norm_weightedCauchyDerivative_le {position weight : Ω → ℝ}
    (hWeightBound : ∀ y, |weight y| ≤ 1) {scale : ℝ≥0} (hs : 0 < scale)
    (k : ℕ) (x : ℝ) (y : Ω) :
    ‖weightedCauchyDerivative position weight scale k x y‖ ≤ uniformCauchyBound scale k := by
  rw [weightedCauchyDerivative, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (hWeightBound y) (abs_nonneg _)).trans ?_
  rw [one_mul]
  exact abs_iteratedDeriv_cauchyPDFReal_le_uniform hs k _

/-- `universalityperturbation2`: all spatial derivatives pass through the
weighted Cauchy integral. -/
theorem iteratedDeriv_cauchyWeightedDensity {μ : Measure Ω} [IsFiniteMeasure μ]
    {position weight : Ω → ℝ} (hPosition : Measurable position) (hWeight : Measurable weight)
    (hWeightBound : ∀ y, |weight y| ≤ 1) {scale : ℝ≥0} (hs : 0 < scale) (k : ℕ) :
    iteratedDeriv k (cauchyWeightedDensity μ position weight scale) = fun x =>
      ∫ y, weight y * iteratedDeriv k (cauchyPDFReal 0 scale) (x - position y) ∂μ := by
  induction k with
  | zero =>
    simp only [iteratedDeriv_zero]
    rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    let F := weightedCauchyDerivative position weight scale k
    let F' := weightedCauchyDerivative position weight scale (k+1)
    have hMeas (n : ℕ) (u : ℝ) :
        AEStronglyMeasurable (weightedCauchyDerivative position weight scale n u) μ :=
      (weightedCauchyDerivative_measurable hPosition hWeight hs n u).aestronglyMeasurable
    have hInt : Integrable (F x) μ :=
      (integrable_const (uniformCauchyBound scale k)).mono' (hMeas k x)
        (ae_of_all _ (norm_weightedCauchyDerivative_le hWeightBound hs k x))
    have hDiff (y : Ω) (u : ℝ) : HasDerivAt (fun v => F v y) (F' u y) u := by
      have hSub : HasDerivAt (fun v : ℝ => v - position y) 1 u :=
        (hasDerivAt_id u).sub_const _
      have h := (hasDerivAt_iteratedDeriv_cauchyPDFReal hs k (u - position y)).comp u hSub
      simpa [F, F', weightedCauchyDerivative, Function.comp_def] using h.const_mul (weight y)
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (F := F) (F' := F') (s := univ) (bound := fun _ => uniformCauchyBound scale (k+1))
      univ_mem (Eventually.of_forall (hMeas k)) hInt (hMeas (k+1) x)
      (ae_of_all _ fun y u _ => norm_weightedCauchyDerivative_le hWeightBound hs (k+1) u y)
      (integrable_const _) (ae_of_all _ fun y u _ => hDiff y u)
    exact h.2.deriv

/-- `universalityperturbation2`: the sharp Cauchy derivative envelope transfers
to signed averages after dropping the sign in the dominating positive integral. -/
theorem abs_iteratedDeriv_cauchyWeightedDensity_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {position weight : Ω → ℝ} (hPosition : Measurable position) (hWeight : Measurable weight)
    (hWeightBound : ∀ y, |weight y| ≤ 1) {scale : ℝ≥0} (hs : 0 < scale) (k : ℕ) (x : ℝ) :
    |iteratedDeriv k (cauchyWeightedDensity μ position weight scale) x| ≤
      ((k.factorial : ℝ) / (scale : ℝ)^k) *
        ∫ y, cauchyPDFReal 0 scale (x-position y) ∂μ := by
  rw [iteratedDeriv_cauchyWeightedDensity hPosition hWeight hWeightBound hs k]
  have hInt (a : Ω → ℝ) (ha : Measurable a) (haBound : ∀ y, |a y| ≤ 1) (n : ℕ) :
      Integrable (weightedCauchyDerivative position a scale n x) μ :=
    (integrable_const (uniformCauchyBound scale n)).mono'
      (weightedCauchyDerivative_measurable hPosition ha hs n x).aestronglyMeasurable
      (ae_of_all _ (norm_weightedCauchyDerivative_le haBound hs n x))
  have hCauchy : Integrable (fun y => cauchyPDFReal 0 scale (x-position y)) μ := by
    have hEq : weightedCauchyDerivative position (fun _ => 1) scale 0 x =
        (fun y => cauchyPDFReal 0 scale (x-position y)) := by
      funext y
      rw [weightedCauchyDerivative, iteratedDeriv_zero, one_mul]
    rw [← hEq]
    exact hInt (fun _ => 1) measurable_const (fun _ => by norm_num) 0
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono (hInt weight hWeight hWeightBound k).norm (hCauchy.const_mul _)
  intro y
  change ‖weight y * iteratedDeriv k (cauchyPDFReal 0 scale) (x - position y)‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (hWeightBound y) (abs_nonneg _)).trans ?_
  rw [one_mul]
  exact abs_iteratedDeriv_cauchyPDFReal_le hs k _

end LevyProbe
