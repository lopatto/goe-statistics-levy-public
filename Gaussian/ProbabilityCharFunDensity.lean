module

public import Gaussian.CauchyFourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Density inversion for probability measures with integrable characteristic function. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped CompactlySupported FourierTransform NNReal Topology

namespace LevyProbe

/-- `universalityperturbation2`: the real inverse characteristic transform,
written with the frequency convention of Mathlib's forward Fourier transform. -/
def probabilityCharFunDensity (μ : Measure ℝ) (x : ℝ) : ℝ :=
  (𝓕 (fun ξ : ℝ => charFun μ (2 * Real.pi * ξ)) x).re

theorem continuous_probabilityCharFunDensity {μ : Measure ℝ}
    (hμ : Integrable (charFun μ)) :
    Continuous (probabilityCharFunDensity μ) :=
  Complex.continuous_re.comp <|
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by fun_prop) (hμ.comp_mul_left' (by positivity : 2 * Real.pi ≠ 0))

/-- `universalityperturbation2`: integrability of the Fourier moments gives
the corresponding differentiability of the inverse characteristic transform. -/
theorem contDiff_probabilityCharFunDensity {μ : Measure ℝ} {N : ℕ∞}
    (hμ : ∀ (n : ℕ), n ≤ N →
      Integrable (fun ξ : ℝ => ‖ξ‖^n * ‖charFun μ (2 * Real.pi * ξ)‖)) :
    ContDiff ℝ N (probabilityCharFunDensity μ) := by
  exact Complex.reCLM.contDiff.comp (Real.contDiff_fourier hμ)

private def cauchyMultiplier (scale : ℝ≥0) (ξ : ℝ) : ℂ :=
  (Real.exp (-(2 * Real.pi * (scale : ℝ)) * |ξ|) : ℂ)

private theorem cauchyMultiplier_norm_le_one (scale : ℝ≥0) (ξ : ℝ) :
    ‖cauchyMultiplier scale ξ‖ ≤ 1 := by
  simp only [cauchyMultiplier, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity : 0 ≤ 2 * Real.pi * (scale : ℝ))) (abs_nonneg ξ)

private theorem cauchyPDFReal_zero_le {scale : ℝ≥0} (hscale : 0 < scale) (x : ℝ) :
    cauchyPDFReal 0 scale x ≤ Real.pi⁻¹ * (scale : ℝ)⁻¹ := by
  rw [cauchyPDFReal_def, sub_zero]
  calc
    _ ≤ Real.pi⁻¹ * (scale : ℝ) * ((scale : ℝ)^2)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (inv_le_inv₀ (by positivity) (by positivity)).2
      exact le_add_of_nonneg_left (sq_nonneg x)
    _ = _ := by field_simp

private theorem fourier_charFun_mul_cauchyMultiplier {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {scale : ℝ≥0} (hscale : 0 < scale) (x : ℝ) :
    𝓕 (fun ξ : ℝ => charFun μ (2 * Real.pi * ξ) * cauchyMultiplier scale ξ) x =
      ((∫ y : ℝ, cauchyPDFReal 0 scale (x - y) ∂μ) : ℂ) := by
  let integrand (ξ y : ℝ) : ℂ :=
    Complex.exp (↑(-2 * Real.pi * ξ * (x - y)) * Complex.I) * cauchyMultiplier scale ξ
  have hM : Integrable (Function.uncurry integrand) ((volume : Measure ℝ).prod μ) := by
    have hI : (∫ ξ, cauchyMultiplier scale ξ) = (cauchyPDFReal 0 scale 0 : ℂ) := by
      simpa [Real.fourier_real_eq_integral_exp_smul, cauchyMultiplier] using
        fourier_exp_neg_abs_eq_cauchyPDFReal hscale 0
    have hcut : Integrable (fun ξ : ℝ => ‖cauchyMultiplier scale ξ‖) :=
      (Integrable.of_integral_ne_zero (by rw [hI]; exact_mod_cast (cauchyPDF_pos 0 hscale.ne' 0).ne')).norm
    refine (hcut.mul_prod (integrable_const (1 : ℝ) (μ := μ))).mono'
      (by dsimp [integrand, cauchyMultiplier, Function.uncurry]; fun_prop) ?_
    filter_upwards with p
    change ‖Complex.exp (↑(-2 * Real.pi * p.1 * (x - p.2)) * Complex.I) *
      cauchyMultiplier scale p.1‖ ≤ ‖cauchyMultiplier scale p.1‖ * 1
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_one]
  calc
    _ = ∫ ξ, ∫ y : ℝ, integrand ξ y ∂μ := by
      rw [Real.fourier_real_eq_integral_exp_smul]
      apply integral_congr_ae
      filter_upwards with ξ
      simp only [smul_eq_mul, charFun_apply_real]
      rw [← integral_mul_const, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      dsimp [integrand]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    _ = ∫ y : ℝ, (∫ ξ, integrand ξ y) ∂μ := integral_integral_swap hM
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [← fourier_exp_neg_abs_eq_cauchyPDFReal hscale (x-y),
        Real.fourier_real_eq_integral_exp_smul]
      simp only [integrand, cauchyMultiplier, smul_eq_mul]

private theorem integral_cauchy_smoothing {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {scale : ℝ≥0} (hscale : 0 < scale) (f : C_c(ℝ, ℝ)) :
    (∫ x, f x * (∫ y : ℝ, cauchyPDFReal 0 scale (x - y) ∂μ)) =
      ∫ x, f x ∂(μ ∗ cauchyMeasure 0 scale) := by
  let p := cauchyPDFReal 0 scale
  have hp : Continuous p := by
    rw [show p = (fun x : ℝ => Real.pi⁻¹ * (scale : ℝ) * ((x - 0)^2 + (scale : ℝ)^2)⁻¹) by
      funext x
      exact cauchyPDFReal_def 0 scale x]
    have hs : 0 < (scale : ℝ) := hscale
    have hp' : Continuous (fun x : ℝ => (x - 0)^2 + (scale : ℝ)^2) := by fun_prop
    exact continuous_const.mul (hp'.inv₀ fun x => (by positivity : 0 < (x - 0)^2 + (scale : ℝ)^2).ne')
  have hMeas : Integrable (Function.uncurry fun x y : ℝ => f x * p (x - y))
      ((volume : Measure ℝ).prod μ) := by
    have hf : Integrable (f : ℝ → ℝ) := f.integrable
    refine (hf.norm.mul_prod (integrable_const (Real.pi⁻¹ * (scale : ℝ)⁻¹) (μ := μ))).mono'
      (by fun_prop) ?_
    filter_upwards with z
    simp only [Function.uncurry, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (cauchyPDF_pos 0 hscale.ne' _).le]
    exact cauchyPDFReal_zero_le hscale _
  calc
    _ = ∫ x, ∫ y : ℝ, f x * p (x-y) ∂μ := by simp_rw [integral_const_mul]; rfl
    _ = ∫ y : ℝ, (∫ x, f x * p (x-y)) ∂μ := integral_integral_swap hMeas
    _ = ∫ y : ℝ, (∫ z, f (y+z) * p z) ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      simpa [add_comm y] using
        (integral_add_right_eq_self (μ := (volume : Measure ℝ))
          (fun x : ℝ => f x * p (x-y)) y).symm
    _ = _ := by
      rw [integral_conv (f.integrable : Integrable (f : ℝ → ℝ) (μ ∗ cauchyMeasure 0 scale))]
      apply integral_congr_ae
      filter_upwards with y
      rw [cauchyMeasure_of_scale_ne_zero _ hscale.ne',
        integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 scale)
          (ae_of_all _ fun z => by simp [cauchyPDF_def])]
      apply integral_congr_ae
      filter_upwards with z
      rw [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos 0 hscale.ne' z).le, smul_eq_mul, mul_comm]

/-- `universalityperturbation2`: an integrable characteristic function has
a continuous nonnegative inverse transform representing the probability
density with respect to Lebesgue measure. -/
theorem probabilityCharFunDensity_spec {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (charFun μ)) :
    (∀ x, 0 ≤ probabilityCharFunDensity μ x) ∧
      μ = volume.withDensity (fun x => ENNReal.ofReal (probabilityCharFunDensity μ x)) := by
  let scale (n : ℕ) : ℝ≥0 := ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hScalePos (n : ℕ) : 0 < scale n := by
    change 0 < 1 / ((n : ℝ) + 1)
    positivity
  have hScaleTendsto : Tendsto (fun n => ((scale n : ℝ≥0) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let g (ξ : ℝ) := charFun μ (2 * Real.pi * ξ)
  let truncated (n : ℕ) (ξ : ℝ) := g ξ * cauchyMultiplier (scale n) ξ
  let approx (n : ℕ) (x : ℝ) := (𝓕 (truncated n) x).re
  have hg : Integrable g := hμ.comp_mul_left' (by positivity : 2 * Real.pi ≠ 0)
  have hm : ∀ n, Integrable (truncated n) := by
    intro n
    refine hg.mono (by dsimp [truncated, cauchyMultiplier]; fun_prop) ?_
    filter_upwards with ξ
    change ‖g ξ * cauchyMultiplier (scale n) ξ‖ ≤ _
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_left (cauchyMultiplier_norm_le_one (scale n) ξ) (norm_nonneg _)
  have hApprox (n : ℕ) (x : ℝ) :
      approx n x = ∫ y : ℝ, cauchyPDFReal 0 (scale n) (x - y) ∂μ := by
    have h := congrArg Complex.re (fourier_charFun_mul_cauchyMultiplier (μ := μ) (hScalePos n) x)
    simpa only [integral_complex_ofReal, Complex.ofReal_re] using h
  have hApproxCont (n : ℕ) : Continuous (approx n) :=
    Complex.continuous_re.comp <|
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) (hm n)
  have hApproxNorm (n : ℕ) (x : ℝ) : ‖approx n x‖ ≤ ∫ ξ, ‖g ξ‖ := by
    apply (Complex.abs_re_le_norm _).trans
    apply (Real.norm_fourier_le_integral_norm _ _).trans
    apply integral_mono (hm n).norm hg.norm
    intro ξ
    change ‖g ξ * cauchyMultiplier (scale n) ξ‖ ≤ _
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_left (cauchyMultiplier_norm_le_one (scale n) ξ) (norm_nonneg _)
  have hLimit (x : ℝ) :
      Tendsto (fun n => approx n x) atTop (𝓝 (probabilityCharFunDensity μ x)) := by
    apply Complex.continuous_re.continuousAt.tendsto.comp
    simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
    apply tendsto_integral_of_dominated_convergence (fun ξ => ‖g ξ‖)
    · intro n
      dsimp [truncated, cauchyMultiplier]
      fun_prop
    · exact hg.norm
    · intro n
      filter_upwards with ξ
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, truncated]
      simpa using mul_le_mul_of_nonneg_left (cauchyMultiplier_norm_le_one (scale n) ξ) (norm_nonneg _)
    · filter_upwards with ξ
      have hCauchy : Tendsto (fun n => cauchyMultiplier (scale n) ξ) atTop (𝓝 1) := by
        have hArg : Tendsto (fun n => -(2 * Real.pi * (scale n : ℝ)) * |ξ|) atTop (𝓝 0) := by
          simpa only [mul_zero, neg_zero, zero_mul] using
            (((tendsto_const_nhds (x := 2 * Real.pi)).mul hScaleTendsto).neg.mul_const |ξ|)
        simpa only [cauchyMultiplier, Real.exp_zero, Complex.ofReal_one] using hArg.rexp.ofReal
      simpa only [truncated, mul_one] using
        tendsto_const_nhds.mul (tendsto_const_nhds.mul hCauchy :
          Tendsto (fun n => g ξ * cauchyMultiplier (scale n) ξ) atTop (𝓝 (g ξ * 1)))
  have hNonneg (x : ℝ) : 0 ≤ probabilityCharFunDensity μ x := by
    apply ge_of_tendsto' (hLimit x)
    intro n
    rw [hApprox]
    exact integral_nonneg (fun _ => (cauchyPDF_pos 0 (hScalePos n).ne' _).le)
  refine ⟨hNonneg, ?_⟩
  have hCont := continuous_probabilityCharFunDensity hμ
  let _ : IsLocallyFiniteMeasure
      ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (probabilityCharFunDensity μ x))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hCont
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let μs (n : ℕ) : ProbabilityMeasure ℝ := ⟨μ ∗ cauchyMeasure 0 (scale n), inferInstance⟩
  let μprob : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  have hWeak : Tendsto μs atTop (𝓝 μprob) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    simp only [μs, μprob, ProbabilityMeasure.coe_mk, charFun_conv, charFun_cauchyMeasure_zero]
    have hCauchy : Tendsto (fun n => Complex.exp (↑(-(scale n : ℝ) * |t|))) atTop (𝓝 1) := by
      simpa using (hScaleTendsto.neg.mul_const |t|).ofReal.cexp
    simpa using tendsto_const_nhds.mul hCauchy
  have hWeakTest :
      Tendsto (fun n => ∫ x, f x ∂(μ ∗ cauchyMeasure 0 (scale n))) atTop (𝓝 (∫ x, f x ∂μ)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hWeak f.toBoundedContinuousFunction
  have hTest :
      Tendsto (fun n => ∫ x, f x * approx n x) atTop
        (𝓝 (∫ x, f x * probabilityCharFunDensity μ x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * ∫ ξ, ‖g ξ‖)
    · intro n
      exact (f.continuous.mul (hApproxCont n)).aestronglyMeasurable
    · exact (f.integrable (μ := (volume : Measure ℝ))).norm.mul_const _
    · intro n
      exact ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hApproxNorm n x) (norm_nonneg _)
    · exact ae_of_all _ fun x => tendsto_const_nhds.mul (hLimit x)
  have hTestEq (n : ℕ) : (∫ x, f x * approx n x) =
      ∫ x, f x ∂(μ ∗ cauchyMeasure 0 (scale n)) := by
    simp_rw [hApprox]
    exact integral_cauchy_smoothing (hScalePos n) f
  simp_rw [hTestEq] at hTest
  have hMeas : Measurable (fun x => ENNReal.ofReal (probabilityCharFunDensity μ x)) :=
    ENNReal.measurable_ofReal.comp hCont.measurable
  rw [tendsto_nhds_unique hWeakTest hTest,
    integral_withDensity_eq_integral_toReal_smul hMeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hNonneg x), smul_eq_mul, mul_comm]

end LevyProbe
