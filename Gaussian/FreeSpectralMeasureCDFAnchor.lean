module

public import Gaussian.MeasureCauchyCDF

/-! Quantitative high-height normalization for a physical mixed spectral law. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- A bounded starting support gives the common one-half Cauchy cumulative
at height `Y`, with explicit errors from the support and variance time. -/
theorem abs_verticalFreeSpectralMeasureCDF_sub_half_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t) (E : ℝ)
    {Y R : ℝ} (hY : 0 < Y) (hR : ∀ᵐ x ∂μ, |x-E| ≤ R) :
    |verticalFreeSpectralMeasureCDF μ t E Y-1/2| ≤ (R+t/Y)/(Real.pi*Y)+t/(2*Real.pi*Y^2) := by
  let z := (E : ℂ)+(Y : ℂ)*Complex.I
  let m := freeSpectralMeasureStieltjes μ t z
  let w := z+(t : ℂ)*m
  let f := fun x : ℝ => Real.pi/2-(w-(x : ℂ)).arg
  have hz : z.im = Y := by simp [z,Complex.mul_im]
  have hzr : z.re = E := by simp [z,Complex.mul_re]
  have hPos : 0 < z.im := hz.symm ▸ hY
  have hIm := (freeSpectralMeasureStieltjes_spec μ ht hPos).1
  have hNorm : ‖m‖ ≤ Y⁻¹ := by
    have h := norm_freeSpectralMeasureStieltjes_le_inv_height μ ht hPos
    rwa [hz] at h
  have hw : Y ≤ w.im := by
    simpa only [w,Complex.add_im,Complex.im_ofReal_mul,hz] using
      le_add_of_nonneg_right (a := Y) (mul_nonneg ht hIm.le)
  have hShift : |w.re-E| ≤ t/Y := by
    simp only [w,Complex.add_re,Complex.re_ofReal_mul,hzr,add_sub_cancel_left,abs_mul,abs_of_nonneg ht]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hNorm) ht
  have hPhase : ∀ᵐ x ∂μ, ‖f x‖ ≤ (R+t/Y)/Y := hR.mono fun x hx => by
    have hi : 0 < (w-(x : ℂ)).im := by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hY.trans_le hw
    unfold f
    rw [Real.norm_eq_abs,pi_div_two_sub_arg_eq_arctan_of_im_pos hi]
    refine Real.abs_arctan_le_abs.trans ?_
    rw [abs_div,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero,
      abs_of_pos (hY.trans_le hw)]
    have hTop : |w.re-x| ≤ R+t/Y := by
      have hx' : |E-x| ≤ R := by rwa [abs_sub_comm]
      exact ((abs_sub_le w.re E x).trans (add_le_add hShift hx')).trans_eq (add_comm _ _)
    exact (div_le_div_of_nonneg_right hTop (hY.trans_le hw).le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans hTop) hY hw)
  have hArg : Integrable (fun x : ℝ => (w-(x : ℂ)).arg) μ := by
    apply Integrable.of_bound (C := Real.pi)
    · exact (Complex.measurable_arg.comp (measurable_const.sub Complex.continuous_ofReal.measurable)).aestronglyMeasurable
    · exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Complex.abs_arg_le_pi _
  have hF : Integrable f μ := (integrable_const _).sub hArg
  have hFBound : |∫ x, f x ∂μ| ≤ (R+t/Y)/Y := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hF.norm (integrable_const _) hPhase).trans_eq ?_)
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  have hQ : |((t : ℂ)*m^2/2).im| ≤ t/(2*Y^2) := by
    rw [show (t : ℂ)*m^2/2 = ((t/2 : ℝ) : ℂ)*m^2 by push_cast; ring,
      Complex.im_ofReal_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ t/2)]
    refine (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by positivity)).trans ?_
    rw [norm_pow]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hNorm 2) (by positivity)).trans_eq ?_
    rw [inv_pow]
    ring
  have hEq : verticalFreeSpectralMeasureCDF μ t E Y-1/2 =
      ((∫ x, f x ∂μ)-((t : ℂ)*m^2/2).im)/Real.pi := by
    unfold verticalFreeSpectralMeasureCDF spectralMeasureFreeCDFAt affineFreeCDFAt
    simp only [affineLogArgument,affineSpectralPosition,id_eq,zero_mul,add_zero,Complex.log_im]
    change 1-((∫ x, (w-(x : ℂ)).arg ∂μ)+((t : ℂ)*m^2/2).im)/Real.pi-1/2 = _
    unfold f
    rw [integral_sub (integrable_const _) hArg,integral_const,Measure.real,measure_univ,
      ENNReal.toReal_one,one_smul]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hEq,abs_div,abs_of_pos Real.pi_pos]
  refine (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hFBound hQ)) Real.pi_pos.le).trans_eq ?_
  ring

end LevyProbe
