module

public import Gaussian.SpectralMeasureStieltjes

/-! Exact changes of energy and height for positive Stieltjes Poisson averages. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

theorem spectralCauchyKernel_im_mk (x E η : ℝ) :
    (spectralCauchyKernel ⟨E,η⟩ x).im = η/((x-E)^2+η^2) := by
  rw [spectralCauchyKernel_im,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub,
    neg_mul_neg,pow_two]

theorem spectralCauchyKernel_im_le_three_at_shift {E A η : ℝ}
    (hη : 0 < η) (hE : |E-A| ≤ η) (x : ℝ) :
    (spectralCauchyKernel ⟨E,η⟩ x).im ≤ 3*(spectralCauchyKernel ⟨A,η⟩ x).im := by
  rw [spectralCauchyKernel_im_mk,spectralCauchyKernel_im_mk,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hDist := (sq_le_sq₀ (abs_nonneg _) hη.le).mpr hE
  rw [sq_abs] at hDist
  have hComp : (x-A)^2+η^2 ≤ 3*((x-E)^2+η^2) := by
    nlinarith only [hDist,sq_nonneg (x-E),sq_nonneg ((x-E)-(E-A))]
  nlinarith only [mul_le_mul_of_nonneg_left hComp hη.le]

theorem im_spectralMeasureStieltjes_le_three_at_shift
    (μ : Measure ℝ) [IsFiniteMeasure μ] {E A η : ℝ}
    (hη : 0 < η) (hE : |E-A| ≤ η) :
    (spectralMeasureStieltjes μ ⟨E,η⟩).im ≤
      3*(spectralMeasureStieltjes μ ⟨A,η⟩).im := by
  have hf := integrable_spectralCauchyKernel μ (z := ⟨E,η⟩) hη
  have hg := integrable_spectralCauchyKernel μ (z := ⟨A,η⟩) hη
  have hRe := integral_im hf
  have hIm := integral_im hg
  change (∫ x, (spectralCauchyKernel ⟨E,η⟩ x).im ∂μ) =
    (spectralMeasureStieltjes μ ⟨E,η⟩).im at hRe
  change (∫ x, (spectralCauchyKernel ⟨A,η⟩ x).im ∂μ) =
    (spectralMeasureStieltjes μ ⟨A,η⟩).im at hIm
  rw [← hRe,← hIm,← integral_const_mul]
  exact integral_mono (Complex.imCLM.integrable_comp hf)
    ((Complex.imCLM.integrable_comp hg).const_mul 3) (spectralCauchyKernel_im_le_three_at_shift hη hE)

theorem spectralCauchyKernel_im_le_height_ratio {η η' : ℝ} (hη : 0 < η)
    (hle : η ≤ η') (E x : ℝ) :
    (spectralCauchyKernel ⟨E,η⟩ x).im ≤ (η'/η)*(spectralCauchyKernel ⟨E,η'⟩ x).im := by
  have hη' := hη.trans_le hle
  rw [spectralCauchyKernel_im_mk,spectralCauchyKernel_im_mk]
  have hSq := pow_le_pow_left₀ hη.le hle 2
  have hP := mul_le_mul_of_nonneg_right hSq (sq_nonneg (x-E))
  have ha : 0 < (x-E)^2+η^2 := by positivity
  have hb : 0 < (x-E)^2+η'^2 := by positivity
  field_simp [ha.ne',hb.ne',hη.ne',ha,hb,hη]
  nlinarith only [hP]

theorem im_spectralMeasureStieltjes_le_height_ratio
    (μ : Measure ℝ) [IsFiniteMeasure μ] {η η' : ℝ} (hη : 0 < η)
    (hle : η ≤ η') (E : ℝ) :
    (spectralMeasureStieltjes μ ⟨E,η⟩).im ≤
      (η'/η)*(spectralMeasureStieltjes μ ⟨E,η'⟩).im := by
  have hf := integrable_spectralCauchyKernel μ (z := ⟨E,η⟩) hη
  have hg := integrable_spectralCauchyKernel μ (z := ⟨E,η'⟩) (hη.trans_le hle)
  have hRe := integral_im hf
  have hIm := integral_im hg
  change (∫ x, (spectralCauchyKernel ⟨E,η⟩ x).im ∂μ) =
    (spectralMeasureStieltjes μ ⟨E,η⟩).im at hRe
  change (∫ x, (spectralCauchyKernel ⟨E,η'⟩ x).im ∂μ) =
    (spectralMeasureStieltjes μ ⟨E,η'⟩).im at hIm
  rw [← hRe,← hIm,← integral_const_mul]
  exact integral_mono (Complex.imCLM.integrable_comp hf)
    ((Complex.imCLM.integrable_comp hg).const_mul _) (spectralCauchyKernel_im_le_height_ratio hη hle E)

end LevyProbe
