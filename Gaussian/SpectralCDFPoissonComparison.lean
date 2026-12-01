module

public import Gaussian.SpectralMeasureStieltjes
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Uniform real CDF discrepancies control Poisson-smoothed spectra at every energy. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace LevyProbe

private theorem spectralCauchyKernel_im_eq_at_real (z : ℂ) (x : ℝ) :
    (spectralCauchyKernel z x).im = z.im/((x-z.re)^2+z.im^2) := by
  rw [spectralCauchyKernel_im,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring_nf

private theorem spectralPoissonLevelSet_eq_Icc {z : ℂ} (hz : 0 < z.im) {t : ℝ}
    (ht : 0 < t) (hT : t ≤ z.im⁻¹) :
    {x : ℝ | t ≤ (spectralCauchyKernel z x).im} =
      Icc (z.re-Real.sqrt (z.im/t-z.im^2)) (z.re+Real.sqrt (z.im/t-z.im^2)) := by
  have hP : 0 ≤ z.im/t-z.im^2 := by
    have hMul : t*z.im ≤ 1 := (le_div_iff₀ hz).mp (by simpa only [one_div] using hT)
    have hSq := mul_le_mul_of_nonneg_right hMul hz.le
    exact sub_nonneg.mpr ((le_div_iff₀ ht).mpr (by linarith only [hSq]))
  ext x
  simp only [mem_ofPred_eq,mem_Icc,spectralCauchyKernel_im_eq_at_real]
  have hDen : 0 < (x-z.re)^2+z.im^2 := by positivity
  rw [le_div_iff₀ hDen, mul_comm t,← le_div_iff₀ ht]
  have he : ((x-z.re)^2+z.im^2 ≤ z.im/t) ↔ (x-z.re)^2 ≤ z.im/t-z.im^2 := by
    constructor <;> intro hi <;> linarith only [hi]
  have hAbs := sq_le_sq₀ (abs_nonneg (x-z.re)) (Real.sqrt_nonneg (z.im/t-z.im^2))
  rw [sq_abs,Real.sq_sqrt hP] at hAbs
  rw [he,hAbs,abs_le]
  constructor <;> intro hi <;> constructor <;> linarith only [hi.1,hi.2]

theorem abs_measureReal_Icc_sub_le_of_CDF (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {δ : ℝ}
    (hClosed : ∀ E : ℝ, |μ.real (Iic E)-ν.real (Iic E)| ≤ δ)
    (hOpen : ∀ E : ℝ, |μ.real (Iio E)-ν.real (Iio E)| ≤ δ) {a b : ℝ} (h : a ≤ b) :
    |μ.real (Icc a b)-ν.real (Icc a b)| ≤ 2*δ := by
  have he : Iic b \ Iio a = Icc a b := by ext x; simp
  have hSub : Iio a ⊆ Iic b := fun x hx => (mem_Iio.mp hx).le.trans h
  rw [← he,measureReal_sdiff hSub measurableSet_Iio,measureReal_sdiff hSub measurableSet_Iio]
  have hE : μ.real (Iic b)-μ.real (Iio a)-(ν.real (Iic b)-ν.real (Iio a)) =
      (μ.real (Iic b)-ν.real (Iic b))-(μ.real (Iio a)-ν.real (Iio a)) := by ring
  rw [hE]
  exact (abs_sub _ _).trans (by linarith only [hClosed b,hOpen a])

/-- A nonnegative bounded kernel whose positive level sets are intervals
transfers interval mass errors with the height range as its exact factor. -/
theorem abs_integral_sub_le_of_interval_levelSets (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : ℝ → ℝ} (hf : Measurable f)
    {U D : ℝ} (hU : 0 ≤ U) (hNonnegative : ∀ x, 0 ≤ f x) (hBound : ∀ x, f x ≤ U)
    (hLevel : ∀ t ∈ Ioc (0 : ℝ) U, ∃ a b : ℝ, a ≤ b ∧ {x | t ≤ f x} = Icc a b)
    (hCDF : ∀ a b : ℝ, a ≤ b → |μ.real (Icc a b)-ν.real (Icc a b)| ≤ D) :
    |(∫ x, f x ∂μ)-(∫ x, f x ∂ν)| ≤ D*U := by
  let J := Ioc (0 : ℝ) U
  let S := fun t => {x : ℝ | t ≤ f x}
  have hLayerClaims (σ : Measure ℝ) [IsFiniteMeasure σ] :
      (∫ x, f x ∂σ) = ∫ t in J, σ.real (S t) := by
    have hInt : Integrable f σ := Integrable.of_bound hf.aestronglyMeasurable U
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hNonnegative x)]; exact hBound x)
    exact hInt.integral_eq_integral_Ioc_meas_le (ae_of_all _ hNonnegative) (ae_of_all _ hBound)
  have hInt (σ : Measure ℝ) [IsFiniteMeasure σ] : IntegrableOn (fun t => σ.real (S t)) J := by
    have hM : Antitone (fun t => σ.real (S t)) := fun _ _ hl => measureReal_mono (fun _ hx => hl.trans hx)
    change Integrable (fun t => σ.real (S t)) (volume.restrict J)
    apply Integrable.of_bound hM.measurable.aestronglyMeasurable (σ.real univ)
    exact ae_of_all _ fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact measureReal_mono (subset_univ _)
  have hAt (t : ℝ) (ht : t ∈ J) : |μ.real (S t)-ν.real (S t)| ≤ D := by
    obtain ⟨a,b,hab,hS⟩ := hLevel t ht
    change |μ.real {x | t ≤ f x}-ν.real {x | t ≤ f x}| ≤ D
    rw [hS]
    exact hCDF a b hab
  rw [hLayerClaims μ,hLayerClaims ν,← integral_sub (hInt μ) (hInt ν),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hF : IntegrableOn (fun t => ‖μ.real (S t)-ν.real (S t)‖) J := ((hInt μ).sub (hInt ν)).norm
  have hK : IntegrableOn (fun _ : ℝ => D) J := by
    change Integrable (fun _ : ℝ => D) (volume.restrict (Ioc 0 U))
    exact integrable_const _
  have hI := setIntegral_mono_on hF hK measurableSet_Ioc (fun t ht => by
    rw [Real.norm_eq_abs]; exact hAt t ht)
  refine hI.trans_eq ?_
  unfold J
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hU,mul_comm]

/-- A common uniform left and closed CDF error gives the sharp height
loss for integrating the positive Poisson kernel. -/
theorem abs_im_spectralMeasureStieltjes_sub_le_of_CDF (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {δ : ℝ}
    (hClosed : ∀ E : ℝ, |μ.real (Iic E)-ν.real (Iic E)| ≤ δ)
    (hOpen : ∀ E : ℝ, |μ.real (Iio E)-ν.real (Iio E)| ≤ δ)
    {z : ℂ} (hz : 0 < z.im) :
    |(spectralMeasureStieltjes μ z).im-(spectralMeasureStieltjes ν z).im| ≤ 2*δ/z.im := by
  let f := fun x => (spectralCauchyKernel z x).im
  have hf : Measurable f := (Complex.continuous_im.comp (continuous_spectralCauchyKernel hz)).measurable
  have hNN (x : ℝ) : 0 ≤ f x := by unfold f; rw [spectralCauchyKernel_im]; positivity
  have hB (x : ℝ) : f x ≤ z.im⁻¹ :=
    (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (norm_spectralCauchyKernel_le_inv_height hz x))
  have hLevel (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) z.im⁻¹) :
      ∃ a b : ℝ, a ≤ b ∧ {x | t ≤ f x} = Icc a b := by
    have hRoot := Real.sqrt_nonneg (z.im/t-z.im^2)
    exact ⟨z.re-Real.sqrt (z.im/t-z.im^2),z.re+Real.sqrt (z.im/t-z.im^2),
      by linarith only [hRoot],spectralPoissonLevelSet_eq_Icc hz ht.1 ht.2⟩
  have hIm (σ : Measure ℝ) [IsFiniteMeasure σ] :
      (∫ x, f x ∂σ) = (spectralMeasureStieltjes σ z).im := integral_im (integrable_spectralCauchyKernel σ hz)
  rw [← hIm μ,← hIm ν]
  exact (abs_integral_sub_le_of_interval_levelSets μ ν hf (inv_nonneg.mpr hz.le) hNN hB hLevel
    (fun _ _ h => abs_measureReal_Icc_sub_le_of_CDF μ ν hClosed hOpen h)).trans_eq (by rw [div_eq_mul_inv])

end LevyProbe
