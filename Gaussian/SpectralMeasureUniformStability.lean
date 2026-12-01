module

public import Gaussian.InterpolationPhysicalBranch
public import Gaussian.SpectralMeasureSpatialDerivative

/-! Uniform denominator and cubic-kernel bounds throughout a physical bulk window. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

theorem norm_integral_spectralCauchyKernel_sq_le_im_div (μ : Measure ℝ) [IsFiniteMeasure μ]
    {w : ℂ} (hw : 0 < w.im) :
    ‖∫ x, (spectralCauchyKernel w x)^2 ∂μ‖ ≤ (spectralMeasureStieltjes μ w).im/w.im := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_pow]
  exact integral_norm_spectralCauchyKernel_sq μ hw

theorem norm_integral_spectralCauchyKernel_sq_le_inv_height_sq
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {w : ℂ} (hw : 0 < w.im) :
    ‖∫ x, (spectralCauchyKernel w x)^2 ∂μ‖ ≤ w.im⁻¹^2 := by
  refine (norm_integral_spectralCauchyKernel_sq_le_im_div μ hw).trans ?_
  have h := (le_abs_self (spectralMeasureStieltjes μ w).im).trans
    ((Complex.abs_im_le_norm _).trans (norm_spectralMeasureStieltjes_le_inv_height μ hw))
  exact (div_le_div_of_nonneg_right h hw.le).trans_eq (by ring)

/-- The microscopic local mass bound and a high-height estimate combine
to keep the same denominator margin at every spectral height. -/
theorem re_subordination_denominator_ge_of_bulk_small_time
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {z w m : ℂ} {t r c C : ℝ} (hη : 0 ≤ z.im) (ht : 0 < t) (hr : 0 < r)
    (hc : 0 ≤ c) (hC : 0 < C) (hTime : t ≤ r^2/2)
    (hw : 0 < w.im) (hW : w = z+(t : ℂ)*m) (hM : m = spectralMeasureStieltjes μ w)
    (hUpper : m.im ≤ C)
    (hMass : w.im ≤ r → c*w.im ≤ μ.real (Icc (w.re-w.im) (w.re+w.im))) :
    min (1/2 : ℝ) (c/(4*C)) ≤
      ((1 : ℂ)-(t : ℂ)*∫ x, (spectralCauchyKernel w x)^2 ∂μ).re := by
  by_cases hLow : w.im ≤ r
  · exact min_half_density_div_upper_le_re_subordination_denominator μ hη ht hc hC hw
      hW hM hUpper (hMass hLow)
  · apply (min_le_left _ _).trans
    let K := ∫ x, (spectralCauchyKernel w x)^2 ∂μ
    have hSq : r^2 ≤ w.im^2 := pow_le_pow_left₀ hr.le (le_of_not_ge hLow) 2
    have hHalf : t*(w.im⁻¹)^2 ≤ 1/2 := by
      rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (sq_pos_of_pos hw)]
      linarith only [hTime,hSq]
    have hNorm : t*K.re ≤ 1/2 :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
        (norm_integral_spectralCauchyKernel_sq_le_inv_height_sq μ hw))) ht.le).trans hHalf
    change 1/2 ≤ ((1 : ℂ)-(t : ℂ)*K).re
    rw [Complex.sub_re,Complex.one_re,Complex.re_ofReal_mul]
    linarith only [hNorm]

theorem norm_integral_spectralCauchyKernel_cube_le_im_div_sq (μ : Measure ℝ) [IsFiniteMeasure μ]
    {w : ℂ} (hw : 0 < w.im) :
    ‖∫ x, (spectralCauchyKernel w x)^3 ∂μ‖ ≤ (spectralMeasureStieltjes μ w).im/w.im^2 := by
  let f := spectralCauchyKernel w
  have hC : Continuous f := continuous_spectralCauchyKernel hw
  have hCub : Integrable (fun x => (f x)^3) μ := Integrable.of_bound
    (hC.pow 3).aestronglyMeasurable (w.im⁻¹^3) (ae_of_all _ fun x => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_spectralCauchyKernel_le_inv_height hw x) _)
  have hProd : Integrable (fun x => (f x)^2) μ := Integrable.of_bound
    (hC.pow 2).aestronglyMeasurable (w.im⁻¹^2) (ae_of_all _ fun x => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_spectralCauchyKernel_le_inv_height hw x) _)
  have hB : Integrable (fun x => w.im⁻¹*‖f x‖^2) μ := by
    simpa only [norm_pow] using hProd.norm.const_mul w.im⁻¹
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono hCub.norm hB (fun x => ?_)).trans_eq ?_
  · change ‖(f x)^3‖ ≤ w.im⁻¹*‖f x‖^2
    rw [norm_pow,pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_spectralCauchyKernel_le_inv_height hw x) (sq_nonneg _)
  · rw [integral_const_mul,integral_norm_spectralCauchyKernel_sq μ hw]
    ring

/-- The cubic moment at the internal argument satisfies the LSY small-time
`t^2` bound whenever the physical imaginary transform has a positive floor. -/
theorem norm_time_sq_mul_integral_spectralCauchyKernel_cube_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] {z w m : ℂ} {t c : ℝ}
    (ht : 0 < t) (hc : 0 < c) (hη : 0 ≤ z.im)
    (hW : w = z+(t : ℂ)*m) (hM : m = spectralMeasureStieltjes μ w)
    (hLow : c ≤ m.im) :
    t^2*‖∫ x, (spectralCauchyKernel w x)^3 ∂μ‖ ≤ c⁻¹ := by
  have hY : w.im = z.im+t*m.im := by
    simpa only [Complex.add_im,Complex.im_ofReal_mul] using congrArg Complex.im hW
  have hm := hc.trans_le hLow
  have hB : t*m.im ≤ w.im := by rw [hY]; linarith only [hη]
  have hw := (mul_pos ht hm).trans_le hB
  have hK := norm_integral_spectralCauchyKernel_cube_le_im_div_sq μ hw
  rw [← hM] at hK
  calc
    _ ≤ t^2*(m.im/w.im^2) := mul_le_mul_of_nonneg_left hK (sq_nonneg _)
    _ ≤ t^2*(m.im/(t*m.im)^2) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hm.le (sq_pos_of_pos (mul_pos ht hm))
        (pow_le_pow_left₀ (mul_pos ht hm).le hB _)) (sq_nonneg _)
    _ = m.im⁻¹ := by field_simp [ht.ne',hm.ne']
    _ ≤ c⁻¹ := inv_anti₀ hc hLow

end LevyProbe
