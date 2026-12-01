module

public import Gaussian.SpectralMeasureStability
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Real mass estimates for the imaginary part of a spectral resolvent. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace LevyProbe

theorem im_spectralCauchyKernel_nonneg {w : ℂ} (hw : 0 ≤ w.im) (x : ℝ) :
    0 ≤ (spectralCauchyKernel w x).im := by
  rw [spectralCauchyKernel_im]
  positivity

theorem inv_two_height_le_im_spectralCauchyKernel {w : ℂ} (hw : 0 < w.im) {x : ℝ}
    (hx : x ∈ Icc (w.re-w.im) (w.re+w.im)) :
    (2*w.im)⁻¹ ≤ (spectralCauchyKernel w x).im := by
  have hb : |x-w.re| ≤ w.im := abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  have hN : ‖(x : ℂ)-w‖^2 = (x-w.re)^2+w.im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_sub]
    ring
  have hSq : (x-w.re)^2 ≤ w.im^2 := by
    nlinarith only [sq_abs (x-w.re), mul_nonneg (sub_nonneg.mpr hb)
      (add_nonneg (abs_nonneg (x-w.re)) hw.le)]
  have hBound : ‖(x : ℂ)-w‖^2 ≤ 2*w.im^2 := by linarith only [hN,hSq]
  have hDen := sq_pos_of_pos (hw.trans_le (le_norm_pole_sub_of_im_pos hw x))
  rw [spectralCauchyKernel_im]
  calc
    (2*w.im)⁻¹ = w.im/(2*w.im^2) := by field_simp [hw.ne']
    _ ≤ _ := div_le_div_of_nonneg_left hw.le hDen hBound

/-- A linear lower mass bound near the internal spectral argument gives a
positive, height-independent lower bound on the imaginary transform. -/
theorem measureReal_heightBall_div_le_im_spectralMeasureStieltjes (μ : Measure ℝ)
    [IsFiniteMeasure μ] {w : ℂ} (hw : 0 < w.im) :
    μ.real (Icc (w.re-w.im) (w.re+w.im))/(2*w.im) ≤ (spectralMeasureStieltjes μ w).im := by
  let I := Icc (w.re-w.im) (w.re+w.im)
  let g := fun x => (spectralCauchyKernel w x).im
  have hI : Integrable g μ := Complex.imCLM.integrable_comp (integrable_spectralCauchyKernel μ hw)
  have hM : (∫ _ : ℝ in I, (2*w.im)⁻¹ ∂μ) ≤ ∫ x in I, g x ∂μ :=
    setIntegral_mono_on (integrableOn_const) hI.integrableOn measurableSet_Icc
      (fun _ hx => inv_two_height_le_im_spectralCauchyKernel hw hx)
  have hConst : (∫ _ : ℝ in I, (2*w.im)⁻¹ ∂μ) = μ.real I/(2*w.im) := by
    simp only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul,div_eq_mul_inv]
  rw [hConst] at hM
  have hIm := integral_im (integrable_spectralCauchyKernel μ hw)
  change (∫ x, g x ∂μ) = (spectralMeasureStieltjes μ w).im at hIm
  rw [← hIm]
  exact hM.trans (setIntegral_le_integral hI (ae_of_all _ fun x =>
    im_spectralCauchyKernel_nonneg hw.le x))

theorem measureReal_heightBall_div_le_integral_im_spectralCauchyKernel_sq (μ : Measure ℝ)
    [IsFiniteMeasure μ] {w : ℂ} (hw : 0 < w.im) :
    μ.real (Icc (w.re-w.im) (w.re+w.im))/(4*w.im^2) ≤
      ∫ x, (spectralCauchyKernel w x).im^2 ∂μ := by
  let I := Icc (w.re-w.im) (w.re+w.im)
  let g := fun x => (spectralCauchyKernel w x).im^2
  have hI : Integrable g μ := integrable_im_spectralCauchyKernel_sq μ hw
  have hM : (∫ _ : ℝ in I, (2*w.im)⁻¹^2 ∂μ) ≤ ∫ x in I, g x ∂μ := by
    apply setIntegral_mono_on integrableOn_const hI.integrableOn measurableSet_Icc
    intro x hx
    change (2*w.im)⁻¹^2 ≤ (spectralCauchyKernel w x).im^2
    exact (sq_le_sq₀ (by positivity) (im_spectralCauchyKernel_nonneg hw.le x)).2
      (inv_two_height_le_im_spectralCauchyKernel hw hx)
  have hInv : (2*w.im)⁻¹^2 = (4*w.im^2)⁻¹ := by
    rw [inv_pow]
    ring_nf
  have hConst : (∫ _ : ℝ in I, (2*w.im)⁻¹^2 ∂μ) = μ.real I/(4*w.im^2) := by
    simp only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul,div_eq_mul_inv,hInv]
  rw [hConst] at hM
  exact hM.trans (setIntegral_le_integral hI (ae_of_all _ fun x => sq_nonneg _))

/-- The universal probability-measure Cauchy-Schwarz bound on the resolvent
transform, with its exact imaginary-part factor. -/
theorem sq_norm_spectralMeasureStieltjes_le_im_div (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {w : ℂ} (hw : 0 < w.im) :
    ‖spectralMeasureStieltjes μ w‖^2 ≤ (spectralMeasureStieltjes μ w).im/w.im := by
  let f := spectralCauchyKernel w
  have hLp : MemLp (fun x => ‖f x‖) (ENNReal.ofReal 2) μ := by
    refine MemLp.of_bound (continuous_spectralCauchyKernel hw).norm.aestronglyMeasurable
      w.im⁻¹ (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_spectralCauchyKernel_le_inv_height hw x
  have hC : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hOne : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const _
  have hBound := integral_mul_le_Lp_mul_Lq_of_nonneg hC
    (ae_of_all _ fun x => norm_nonneg (f x)) (ae_of_all _ fun _ => zero_le_one) hLp hOne
  have hQ : (∫ x, ‖f x‖ ∂μ) ≤ Real.sqrt ((spectralMeasureStieltjes μ w).im/w.im) := by
    simp only [mul_one, Real.rpow_two, one_pow, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_smul, ← Real.sqrt_eq_rpow, Real.sqrt_one] at hBound
    change (∫ x, ‖f x‖ ∂μ) ≤ Real.sqrt (∫ x, ‖spectralCauchyKernel w x‖^2 ∂μ) at hBound
    rwa [integral_norm_spectralCauchyKernel_sq μ hw] at hBound
  have hF := (norm_integral_le_integral_norm (μ := μ) f).trans hQ
  have hS := (sq_le_sq₀ (norm_nonneg (spectralMeasureStieltjes μ w)) (Real.sqrt_nonneg _)).2 hF
  rwa [Real.sq_sqrt (div_nonneg (spectralMeasureStieltjes_im_pos μ hw).le hw.le)] at hS

/-- The physical transform has a universal time-dependent bound. -/
theorem sq_norm_subordination_le_inv_time (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} {z m : ℂ} (ht : 0 < t) (hη : 0 ≤ z.im) (hm : 0 < m.im)
    (hM : spectralMeasureStieltjes μ (z+(t : ℂ)*m) = m) :
    ‖m‖^2 ≤ t⁻¹ := by
  let w := z+(t : ℂ)*m
  have hY : w.im = z.im+t*m.im := by simp [w,Complex.add_im]
  have hw : 0 < w.im := by rw [hY]; exact add_pos_of_nonneg_of_pos hη (mul_pos ht hm)
  have h := sq_norm_spectralMeasureStieltjes_le_im_div μ hw
  change spectralMeasureStieltjes μ w = m at hM
  rw [hM] at h
  have hInv : m.im/w.im ≤ t⁻¹ := by
    rw [← one_div,div_le_div_iff₀ hw ht,hY]
    linarith only [hη]
  exact h.trans hInv

/-- Any physical subordination point moves at most the square root of the
variance time, even at a real external energy. -/
theorem norm_subordination_shift_le_sqrt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} {z m : ℂ} (ht : 0 < t) (hη : 0 ≤ z.im) (hm : 0 < m.im)
    (hM : spectralMeasureStieltjes μ (z+(t : ℂ)*m) = m) :
    ‖(t : ℂ)*m‖ ≤ Real.sqrt t := by
  have h := sq_norm_subordination_le_inv_time μ ht hη hm hM
  have hBound : (t*‖m‖)^2 ≤ t := by
    rw [mul_pow]
    calc
      _ ≤ t^2*t⁻¹ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = t := by field_simp [ht.ne']
  rw [norm_mul,Complex.norm_of_nonneg ht.le]
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).1
  rwa [Real.sq_sqrt ht.le]

end LevyProbe
