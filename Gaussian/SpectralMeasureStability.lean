module

public import Gaussian.SpectralMeasureDerivative
public import Gaussian.ScalarMeasureSubordination

/-! Real-part stability identities for scalar subordination of general spectral laws. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

theorem integrable_im_spectralCauchyKernel_sq (μ : Measure ℝ) [IsFiniteMeasure μ]
    {w : ℂ} (hw : 0 < w.im) :
    Integrable (fun x => (spectralCauchyKernel w x).im^2) μ := by
  refine Integrable.of_bound
    ((Complex.continuous_im.comp (continuous_spectralCauchyKernel hw)).pow 2).aestronglyMeasurable
    (w.im⁻¹^2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hb := (Complex.abs_im_le_norm (spectralCauchyKernel w x)).trans
    (norm_spectralCauchyKernel_le_inv_height hw x)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hb)
    (add_nonneg (abs_nonneg (spectralCauchyKernel w x).im) (inv_nonneg.mpr hw.le)),
    sq_abs (spectralCauchyKernel w x).im]

/-- The real part of the squared resolvent subtracts twice its squared
Poisson component from its squared modulus. -/
theorem re_integral_spectralCauchyKernel_sq (μ : Measure ℝ) [IsFiniteMeasure μ]
    {w : ℂ} (hw : 0 < w.im) :
    (∫ x, (spectralCauchyKernel w x)^2 ∂μ).re =
      (spectralMeasureStieltjes μ w).im/w.im - 2*(∫ x, (spectralCauchyKernel w x).im^2 ∂μ) := by
  let f := spectralCauchyKernel w
  have hProd : Integrable (fun x => (f x)^2) μ := by
    simpa only [f,pow_two] using integrable_spectralCauchyKernel_product μ hw hw
  have hNorm : Integrable (fun x => ‖f x‖^2) μ := by
    simpa only [f,norm_pow] using hProd.norm
  have hSquare := integrable_im_spectralCauchyKernel_sq μ hw
  rw [← integral_norm_spectralCauchyKernel_sq μ hw, ← integral_const_mul,
    ← integral_sub hNorm (hSquare.const_mul _)]
  have hRe := integral_re hProd
  change (∫ x, ((f x)^2).re ∂μ) = (∫ x, (f x)^2 ∂μ).re at hRe
  change (∫ x, (f x)^2 ∂μ).re =
    ∫ x, ‖f x‖^2-2*(f x).im^2 ∂μ
  rw [← hRe]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,pow_two,Complex.mul_re]
    ring

/-- Positive external height and the squared Poisson component both contribute
with a positive sign to the real part of the stability denominator. -/
theorem re_subordination_denominator (μ : Measure ℝ) [IsFiniteMeasure μ]
    {z w m : ℂ} {t : ℝ} (hw : 0 < w.im) (hW : w = z+(t : ℂ)*m)
    (hM : m = spectralMeasureStieltjes μ w) :
    ((1 : ℂ)-(t : ℂ)*∫ x, (spectralCauchyKernel w x)^2 ∂μ).re =
      z.im/w.im + 2*t*(∫ x, (spectralCauchyKernel w x).im^2 ∂μ) := by
  have hY : w.im = z.im+t*m.im := by
    simpa only [Complex.add_im,Complex.im_ofReal_mul] using congrArg Complex.im hW
  rw [Complex.sub_re,Complex.one_re,Complex.re_ofReal_mul,re_integral_spectralCauchyKernel_sq μ hw,← hM]
  field_simp [hw.ne']
  linear_combination hY

/-- Any physical solution at real external energy with positive internal height
has a nonsingular stability factor for a probability starting law. -/
theorem subordination_denominator_ne_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {z w m : ℂ} {t : ℝ} (hη : 0 ≤ z.im) (ht : 0 < t)
    (hw : 0 < w.im) (hW : w = z+(t : ℂ)*m) (hM : m = spectralMeasureStieltjes μ w) :
    (1 : ℂ)-(t : ℂ)*∫ x, (spectralCauchyKernel w x)^2 ∂μ ≠ 0 := by
  let g := fun x => (spectralCauchyKernel w x).im^2
  have hPos (x : ℝ) : 0 < g x := by
    change 0 < (spectralCauchyKernel w x).im^2
    rw [spectralCauchyKernel_im]
    exact sq_pos_of_pos (div_pos hw (sq_pos_of_pos (hw.trans_le (le_norm_pole_sub_of_im_pos hw x))))
  have hSupport : Function.support g = univ := by
    ext x
    simp only [Function.mem_support,Set.mem_univ,iff_true]
    exact (hPos x).ne'
  have hInt : 0 < ∫ x, g x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hPos x).le)
      (integrable_im_spectralCauchyKernel_sq μ hw),hSupport,measure_univ]
    norm_num
  intro hZero
  have hRe := re_subordination_denominator μ hw hW hM
  rw [hZero,Complex.zero_re] at hRe
  exact (add_pos_of_nonneg_of_pos (div_nonneg hη hw.le)
    (mul_pos (mul_pos (by norm_num) ht) hInt)).ne' hRe.symm

end LevyProbe
