module

public import Gaussian.NativeQuantileCumulatives
public import Gaussian.PoissonHeightComparisons
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The semicircle law in the spectral-measure normalization, and a uniform Poisson bound. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace LevyProbe

/-- The normalizing density on the full real spectral line. -/
def semicircleSpectralMeasure : Measure ℝ :=
  volume.withDensity fun E => ENNReal.ofReal (semicircleDensity E)

instance : IsFiniteMeasure semicircleSpectralMeasure :=
  isFiniteMeasure_withDensity integrable_semicircleDensity_native.lintegral_lt_top.ne

/-- Both open and closed distribution functions of this atom-free measure
are the exact cumulative of the semicircle density. -/
theorem semicircleSpectralMeasure_real_apply {s : Set ℝ} (hs : MeasurableSet s) :
    semicircleSpectralMeasure.real s = ∫ E in s, semicircleDensity E := by
  rw [semicircleSpectralMeasure,Measure.real,withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ semicircleDensity_nonneg_native)
    integrable_semicircleDensity_native.aestronglyMeasurable.restrict).symm

theorem semicircleDensity_le_inv_pi (E : ℝ) : semicircleDensity E ≤ Real.pi⁻¹ := by
  have hR : max (4-E^2) 0 ≤ (4 : ℝ) := max_le (by nlinarith only [sq_nonneg E]) (by norm_num)
  have hS : Real.sqrt (max (4-E^2) 0) ≤ 2 :=
    (Real.sqrt_le_sqrt hR).trans_eq (by simpa only [show (2 : ℝ)^2 = 4 by norm_num] using Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2))
  unfold semicircleDensity
  rw [div_le_iff₀ (by positivity : 0 < 2*Real.pi)]
  have he : Real.pi⁻¹*(2*Real.pi) = 2 := by field_simp [Real.pi_ne_zero]
  rwa [he]

/-- Its imaginary Stieltjes transform is everywhere bounded by one,
by the exact integral of the Cauchy density. -/
theorem im_spectralMeasureStieltjes_semicircleSpectralMeasure_le_one {z : ℂ} (hz : 0 < z.im) :
    (spectralMeasureStieltjes semicircleSpectralMeasure z).im ≤ 1 := by
  let γ : ℝ≥0 := ⟨z.im,hz.le⟩
  let f := fun x => (spectralCauchyKernel z x).im
  have hγ : γ ≠ 0 := fun h => hz.ne' (congrArg (fun u : ℝ≥0 => (u : ℝ)) h)
  have hP (x : ℝ) : f x = Real.pi*cauchyPDFReal z.re γ x := by
    rw [cauchyPDFReal_def]
    change (spectralCauchyKernel ⟨z.re,z.im⟩ x).im = _
    rw [spectralCauchyKernel_im_mk,div_eq_mul_inv]
    change z.im*((x-z.re)^2+z.im^2)⁻¹ =
      Real.pi*(Real.pi⁻¹*z.im*((x-z.re)^2+z.im^2)⁻¹)
    field_simp [Real.pi_ne_zero]
  have hF : Integrable f := by
    have h := (integrable_cauchyPDFReal z.re (γ := γ)).const_mul Real.pi
    exact h.congr (ae_of_all _ fun x => (hP x).symm)
  have hFPos (x : ℝ) : 0 ≤ f x := by rw [hP]; exact mul_nonneg Real.pi_pos.le (cauchyPDF_pos z.re hγ x).le
  have hL : Integrable (fun x => semicircleDensity x*f x) := by
    apply (integrable_semicircleDensity_native.const_mul z.im⁻¹).mono'
    · exact (continuous_semicircleDensity_native.mul
        (Complex.continuous_im.comp (continuous_spectralCauchyKernel hz))).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (semicircleDensity_nonneg_native x) (hFPos x)),mul_comm]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        ((Complex.abs_im_le_norm _).trans (norm_spectralCauchyKernel_le_inv_height hz x)))
          (semicircleDensity_nonneg_native x)
  have hI := (integral_im (integrable_spectralCauchyKernel semicircleSpectralMeasure hz)).symm
  change (spectralMeasureStieltjes semicircleSpectralMeasure z).im =
    ∫ x, f x ∂semicircleSpectralMeasure at hI
  rw [hI,semicircleSpectralMeasure,integral_withDensity_eq_integral_toReal_smul
    continuous_semicircleDensity_native.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (semicircleDensity_nonneg_native _), smul_eq_mul]
  refine (integral_mono hL (hF.const_mul Real.pi⁻¹) (fun x =>
    mul_le_mul_of_nonneg_right (semicircleDensity_le_inv_pi x) (hFPos x))).trans_eq ?_
  simp_rw [hP,← mul_assoc,inv_mul_cancel₀ Real.pi_ne_zero,one_mul]
  exact integral_cauchyPDFReal_eq_one z.re hγ

end LevyProbe
