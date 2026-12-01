module

public import Gaussian.SpectralMeasureStieltjes
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Positive-height comparison and quadratic norm identities for spectral measures. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace LevyProbe

theorem spectralMeasureStieltjes_im_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {z : ℂ} (hz : 0 < z.im) : 0 < (spectralMeasureStieltjes μ z).im := by
  let g := fun x : ℝ => z.im/‖(x : ℂ)-z‖^2
  have hg (x : ℝ) : 0 < g x :=
    div_pos hz (sq_pos_of_pos (hz.trans_le (le_norm_pole_sub_of_im_pos hz x)))
  have hI : Integrable g μ := by
    have h := Complex.imCLM.integrable_comp (integrable_spectralCauchyKernel μ hz)
    change Integrable (fun x => (spectralCauchyKernel z x).im) μ at h
    simpa only [spectralCauchyKernel_im] using h
  have hs : Function.support g = univ := by
    ext x
    simp only [Function.mem_support,Set.mem_univ,iff_true]
    exact (hg x).ne'
  rw [spectralMeasureStieltjes_im_eq_integral μ hz]
  change 0 < ∫ x, g x ∂μ
  rw [integral_pos_iff_support_of_nonneg (fun x => (hg x).le) hI,hs,measure_univ]
  norm_num

theorem norm_spectralMeasureStieltjes_le_inv_height (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {z : ℂ} (hz : 0 < z.im) : ‖spectralMeasureStieltjes μ z‖ ≤ z.im⁻¹ := by
  unfold spectralMeasureStieltjes
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := integral_mono (integrable_spectralCauchyKernel μ hz).norm
    (integrable_const (z.im⁻¹)) (norm_spectralCauchyKernel_le_inv_height hz)
  simpa only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using h

/-- The squared resolvent kernel integrates to the imaginary Stieltjes
transform divided by the spectral height. -/
theorem integral_norm_spectralCauchyKernel_sq (μ : Measure ℝ) [IsFiniteMeasure μ]
    {z : ℂ} (hz : 0 < z.im) :
    (∫ x, ‖spectralCauchyKernel z x‖^2 ∂μ) = (spectralMeasureStieltjes μ z).im/z.im := by
  rw [spectralMeasureStieltjes_im_eq_integral μ hz,div_eq_mul_inv,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  unfold spectralCauchyKernel
  rw [norm_inv,inv_pow]
  field_simp [hz.ne', (hz.trans_le (le_norm_pole_sub_of_im_pos hz x)).ne']

/-- Comparing two spectral arguments preserves the exact Cauchy–Schwarz
weights that make the scalar free-convolution equation stable. -/
theorem norm_spectralMeasureStieltjes_sub_le_im_weights (μ : Measure ℝ) [IsFiniteMeasure μ]
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖spectralMeasureStieltjes μ z-spectralMeasureStieltjes μ w‖ ≤
      ‖z-w‖*Real.sqrt ((spectralMeasureStieltjes μ z).im/z.im)*
        Real.sqrt ((spectralMeasureStieltjes μ w).im/w.im) := by
  let f := spectralCauchyKernel z
  let g := spectralCauchyKernel w
  have hEq (x : ℝ) : f x-g x = (z-w)*(f x*g x) := by
    unfold f g spectralCauchyKernel
    field_simp [pole_sub_ne_zero_of_im_pos hz x,pole_sub_ne_zero_of_im_pos hw x]
    <;> ring
  have hNorm (x : ℝ) : ‖f x-g x‖ = ‖z-w‖*(‖f x‖*‖g x‖) := by
    rw [hEq,norm_mul,norm_mul]
  have hLp (u : ℂ) (hu : 0 < u.im) :
      MemLp (fun x => ‖spectralCauchyKernel u x‖) (ENNReal.ofReal 2) μ := by
    refine MemLp.of_bound (continuous_spectralCauchyKernel hu).norm.aestronglyMeasurable
      u.im⁻¹ (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_spectralCauchyKernel_le_inv_height hu x
  have hC : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hBound := integral_mul_le_Lp_mul_Lq_of_nonneg hC
    (Eventually.of_forall fun x => norm_nonneg (f x))
    (Eventually.of_forall fun x => norm_nonneg (g x)) (hLp z hz) (hLp w hw)
  have hUse : (∫ x, ‖f x‖*‖g x‖ ∂μ) ≤
      Real.sqrt ((spectralMeasureStieltjes μ z).im/z.im)*
        Real.sqrt ((spectralMeasureStieltjes μ w).im/w.im) := by
    simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at hBound
    change (∫ x, ‖f x‖*‖g x‖ ∂μ) ≤ (Real.sqrt (∫ x, ‖spectralCauchyKernel z x‖^2 ∂μ))*
      (Real.sqrt (∫ x, ‖spectralCauchyKernel w x‖^2 ∂μ)) at hBound
    rwa [integral_norm_spectralCauchyKernel_sq μ hz,integral_norm_spectralCauchyKernel_sq μ hw] at hBound
  unfold spectralMeasureStieltjes at ⊢
  change ‖(∫ x, f x ∂μ)-(∫ x, g x ∂μ)‖ ≤ _
  rw [← integral_sub (integrable_spectralCauchyKernel μ hz) (integrable_spectralCauchyKernel μ hw)]
  refine (norm_integral_le_integral_norm _).trans ?_
  change (∫ x, ‖f x-g x‖ ∂μ) ≤ _
  simp_rw [hNorm]
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hUse (norm_nonneg _)

/-- Replacing the Poisson weights by their uniform positive-height bounds
gives a Lipschitz estimate on any closed upper strip. -/
theorem norm_spectralMeasureStieltjes_sub_le_inv_heights (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖spectralMeasureStieltjes μ z-spectralMeasureStieltjes μ w‖ ≤
      ‖z-w‖/(z.im*w.im) := by
  have hRoot (u : ℂ) (hu : 0 < u.im) :
      Real.sqrt ((spectralMeasureStieltjes μ u).im/u.im) ≤ u.im⁻¹ := by
    have hIm := (le_abs_self _).trans ((Complex.abs_im_le_norm (spectralMeasureStieltjes μ u)).trans
      (norm_spectralMeasureStieltjes_le_inv_height μ hu))
    have h := div_le_div_of_nonneg_right hIm hu.le
    have hE : u.im⁻¹/u.im = (u.im⁻¹)^2 := by rw [div_eq_mul_inv,pow_two]
    rw [hE] at h
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (inv_nonneg.mpr hu.le))
  refine (norm_spectralMeasureStieltjes_sub_le_im_weights μ hz hw).trans ?_
  have h := mul_le_mul (hRoot z hz) (hRoot w hw) (Real.sqrt_nonneg _) (inv_nonneg.mpr hz.le)
  rw [mul_assoc]
  calc
    _ ≤ ‖z-w‖*(z.im⁻¹*w.im⁻¹) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by rw [div_eq_mul_inv,mul_inv]

end LevyProbe
