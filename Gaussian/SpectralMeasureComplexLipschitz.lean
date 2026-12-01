module

public import Gaussian.SpectralMeasureDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-! Spectral regularity between two positive internal arguments. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- Uniform control of the squared resolvent on the line segment gives
the corresponding Stieltjes Lipschitz estimate. -/
theorem norm_spectralMeasureStieltjes_sub_le_of_segment_bound
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {w v : ℂ} (hw : 0 < w.im) (hv : 0 < v.im)
    (B : ℝ)
    (hB : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖∫ x, (spectralCauchyKernel (v+(r : ℂ)*(w-v)) x)^2 ∂μ‖ ≤ B) :
    ‖spectralMeasureStieltjes μ w-spectralMeasureStieltjes μ v‖ ≤ B*‖w-v‖ := by
  let z := fun r : ℝ => v+(r : ℂ)*(w-v)
  have hz (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : 0 < (z r).im := by
    change 0 < (v+(r : ℂ)*(w-v)).im
    rw [Complex.add_im,Complex.im_ofReal_mul,Complex.sub_im]
    by_cases he : r=1
    · simpa [he] using hw
    · have hDec : 0 < 1-r := sub_pos.mpr (lt_of_le_of_ne hr.2 he)
      nlinarith only [mul_pos hDec hv, mul_nonneg hr.1 hw.le]
  have hD (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun r => spectralMeasureStieltjes μ (z r))
        ((∫ x, (spectralCauchyKernel (z r) x)^2 ∂μ)*(w-v)) (Icc 0 1) r := by
    have hI := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_id r)
    have hZ : HasDerivAt z (w-v) r := by
      simpa only [z,Function.comp_apply,id_eq,Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul]
        using (hI.mul_const (w-v)).const_add v
    exact ((hasDerivAt_spectralMeasureStieltjes μ (hz r hr)).comp r hZ).hasDerivWithinAt
  have hBd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      ‖(∫ x, (spectralCauchyKernel (z r) x)^2 ∂μ)*(w-v)‖ ≤ B*‖w-v‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB r hr) (norm_nonneg _)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hBd
    (convex_Icc (0 : ℝ) 1) (by norm_num : (0 : ℝ) ∈ Icc 0 1) (by norm_num : (1 : ℝ) ∈ Icc 0 1)
  have hZ₀ : z 0=v := by simp [z]
  have hZ₁ : z 1=w := by simp [z]
  simpa only [hZ₀,hZ₁,sub_zero,norm_one,mul_one] using h

end LevyProbe
