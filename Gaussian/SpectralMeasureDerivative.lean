module

public import Gaussian.SpectralMeasureStieltjes
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Complex differentiation of the positive-height Stieltjes transform. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

theorem spectralCauchyKernel_sub_eq_mul_product (z w : ℂ)
    (hz : 0 < z.im) (hw : 0 < w.im) (x : ℝ) :
    spectralCauchyKernel z x-spectralCauchyKernel w x =
      (z-w)*(spectralCauchyKernel z x*spectralCauchyKernel w x) := by
  unfold spectralCauchyKernel
  field_simp [pole_sub_ne_zero_of_im_pos hz x,pole_sub_ne_zero_of_im_pos hw x]
  <;> ring

theorem integrable_spectralCauchyKernel_product (μ : Measure ℝ) [IsFiniteMeasure μ]
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    Integrable (fun x => spectralCauchyKernel z x*spectralCauchyKernel w x) μ := by
  refine Integrable.of_bound ((continuous_spectralCauchyKernel hz).mul
    (continuous_spectralCauchyKernel hw)).aestronglyMeasurable (z.im⁻¹*w.im⁻¹) (ae_of_all _ ?_)
  intro x
  rw [norm_mul]
  exact mul_le_mul (norm_spectralCauchyKernel_le_inv_height hz x)
    (norm_spectralCauchyKernel_le_inv_height hw x) (norm_nonneg _) (inv_nonneg.mpr hz.le)

theorem spectralMeasureStieltjes_sub_eq_mul_integral_product (μ : Measure ℝ) [IsFiniteMeasure μ]
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    spectralMeasureStieltjes μ z-spectralMeasureStieltjes μ w =
      (z-w)*∫ x, spectralCauchyKernel z x*spectralCauchyKernel w x ∂μ := by
  unfold spectralMeasureStieltjes
  rw [← integral_sub (integrable_spectralCauchyKernel μ hz) (integrable_spectralCauchyKernel μ hw),
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (spectralCauchyKernel_sub_eq_mul_product z w hz hw))

/-- At every positive height the derivative is the integral of the
squared resolvent kernel, including for a mixed continuous and atomic law. -/
theorem hasDerivAt_spectralMeasureStieltjes (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (spectralMeasureStieltjes μ)
      (∫ x, (spectralCauchyKernel z x)^2 ∂μ) z := by
  let f := spectralCauchyKernel z
  let P := fun w : ℂ => ∫ x, spectralCauchyKernel w x*f x ∂μ
  have hPz : P z = ∫ x, (spectralCauchyKernel z x)^2 ∂μ := by
    simp only [P,f,pow_two]
  have hNear : ∀ᶠ w in 𝓝[≠] z, z.im/2 < w.im :=
    ((Complex.continuous_im.continuousAt (x := z)).eventually (lt_mem_nhds (half_lt_self hz))).filter_mono
      nhdsWithin_le_nhds
  have hBound {w : ℂ} (hw : z.im/2 < w.im) :
      ‖P w-P z‖ ≤ (2/z.im^3)*‖w-z‖ := by
    have hwp := (half_pos hz).trans hw
    unfold P
    rw [← integral_sub (integrable_spectralCauchyKernel_product μ hwp hz)
      (integrable_spectralCauchyKernel_product μ hz hz)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hg : Integrable (fun x => ‖spectralCauchyKernel w x*f x-f x*f x‖) μ :=
      ((integrable_spectralCauchyKernel_product μ hwp hz).sub
        (integrable_spectralCauchyKernel_product μ hz hz)).norm
    have h := integral_mono hg (integrable_const ((2/z.im^3)*‖w-z‖)) fun x => ?_
    · simpa only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using h
    · change ‖spectralCauchyKernel w x*f x-f x*f x‖ ≤ _
      rw [← sub_mul,show spectralCauchyKernel w x-f x = _ from
        spectralCauchyKernel_sub_eq_mul_product w z hwp hz x,norm_mul,norm_mul,norm_mul]
      have hA : w.im⁻¹ ≤ 2/z.im := by
        have h := inv_anti₀ (half_pos hz) hw.le
        simpa only [inv_div,one_div] using h
      have hB := (norm_spectralCauchyKernel_le_inv_height hwp x).trans hA
      have hZ := norm_spectralCauchyKernel_le_inv_height hz x
      calc
        _ ≤ ‖w-z‖*((2/z.im)*z.im⁻¹)*z.im⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul hB hZ (norm_nonneg _) (by positivity)) (norm_nonneg _))
            hZ (norm_nonneg _) (by positivity)
        _ = _ := by field_simp [hz.ne']
  have hLim : Tendsto P (𝓝[≠] z) (𝓝 (P z)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hD : Tendsto (fun w : ℂ => ‖w-z‖) (𝓝[≠] z) (𝓝 0) := by
      have hC : Continuous (fun w : ℂ => ‖w-z‖) := (continuous_id.sub continuous_const).norm
      simpa only [sub_self,norm_zero] using
        (hC.continuousAt (x := z)).tendsto.mono_left (nhdsWithin_le_nhds (s := ({z} : Set ℂ)ᶜ))
    simp only [dist_eq_norm]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hNear.mono fun _ hw => hBound hw)
      (by simpa only [mul_zero] using hD.const_mul (2/z.im^3))
  rw [← hPz,hasDerivAt_iff_tendsto_slope]
  refine hLim.congr' ?_
  filter_upwards [hNear,self_mem_nhdsWithin (s := ({z} : Set ℂ)ᶜ) (a := z)] with w hw hne
  have hne' : w-z ≠ 0 := sub_ne_zero.mpr hne
  symm
  rw [slope_def_module,smul_eq_mul,
    spectralMeasureStieltjes_sub_eq_mul_integral_product μ ((half_pos hz).trans hw) hz,
    ← mul_assoc,inv_mul_cancel₀ hne',one_mul]

end LevyProbe
