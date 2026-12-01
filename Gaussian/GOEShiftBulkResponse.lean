module

public import Gaussian.GOEShiftVarianceMain
public import Gaussian.GOECDFResolventTransfer
import Mathlib.MeasureTheory.Function.L2Space

/-! Bulk stability and a small-height bound on the main loop term. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal

namespace LevyProbe

/-- The semicircle loop slope is uniformly bounded below on a fixed interior
energy interval, even as the height tends to zero. -/
theorem two_sub_abs_le_norm_goeSemicircleSlope (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    2 - |E| ≤ ‖(E : ℂ) + (η : ℂ) * Complex.I + 2 * goeSemicircleStieltjes E η‖ := by
  let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
  let m := goeSemicircleStieltjes E η
  let b := z + 2*m
  change 2 - |E| ≤ ‖b‖
  by_cases hE : |E| ≤ 2
  · have hb : b^2 = (z-2)*(z+2) := by
      have hr : 1+z*m+m^2=0 := goeSemicircleStieltjes_quadratic E hη
      dsimp only [b]
      linear_combination 4 * hr
    have hLeft : 2-|E| ≤ ‖z-2‖ := by
      calc
        _ ≤ 2-E := sub_le_sub_left (le_abs_self E) 2
        _ = -(z-2).re := by simp [z, Complex.mul_re]
        _ ≤ |(z-2).re| := neg_le_abs _
        _ ≤ _ := Complex.abs_re_le_norm _
    have hRight : 2-|E| ≤ ‖z+2‖ := by
      calc
        _ ≤ E+2 := by linarith only [neg_abs_le E]
        _ = (z+2).re := by simp [z, Complex.mul_re]
        _ ≤ |(z+2).re| := le_abs_self _
        _ ≤ _ := Complex.abs_re_le_norm _
    have hSq : ‖b‖^2 = ‖z-2‖*‖z+2‖ := by rw [← norm_pow, hb, norm_mul]
    have hProd := mul_le_mul hLeft hRight (sub_nonneg.mpr hE) (norm_nonneg _)
    nlinarith only [hSq, hProd, norm_nonneg b]
  · exact (sub_nonpos.mpr (le_of_not_ge hE)).trans (norm_nonneg _)

theorem semicircleDensity_le_inv_pi (x : ℝ) : semicircleDensity x ≤ Real.pi⁻¹ := by
  have hS : Real.sqrt (max (4-x^2) 0) ≤ 2 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num, max_le (by nlinarith only [sq_nonneg x]) (sq_nonneg _)⟩
  unfold semicircleDensity
  calc
    _ ≤ 2 / (2*Real.pi) := div_le_div_of_nonneg_right hS (by positivity)
    _ = Real.pi⁻¹ := by field_simp [Real.pi_pos.ne']

/-- At small nonzero height the semicircle response is controlled in terms
of the slope supremum and its `L¹` norm. -/
theorem norm_goeSemicircleWeightedStieltjes_le_sqrt
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f)
    {C : ℝ} (hC : ∀ x, |deriv f x| ≤ C) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    ‖goeSemicircleWeightedStieltjes f E η‖ ≤
      Real.pi⁻¹ * Real.sqrt (C * ∫ x, |deriv f x|) * Real.sqrt (Real.pi / |η|) := by
  let A (x : ℝ) := |deriv f x|
  let R (x : ℝ) := ‖helfferScalarResolvent x E η‖
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hAc : Continuous A := hf.continuous_deriv_one.abs
  have hRc : Continuous R := (continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_helfferScalarResolvent_spectral x E hη).continuousAt).norm
  have hAI : Integrable A :=
    hAc.integrable_of_hasCompactSupport (hfs.deriv.comp_left abs_zero)
  have hA2 : Integrable (fun x => A x^2) := by
    refine (hAI.mul_const C).mono' (hAc.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
  have hRmass : (∫ x, R x^2) = Real.pi / |η| := integral_norm_helfferScalarResolvent_sq E hη
  have hR2 : Integrable (fun x => R x^2) :=
    Integrable.of_integral_ne_zero (hRmass ▸ div_ne_zero Real.pi_pos.ne' (abs_pos.mpr hη).ne')
  have hAR : Integrable (fun x => A x * R x) := by
    refine (hAI.mul_const |η|⁻¹).mono' (hAc.mul hRc).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (norm_helfferScalarResolvent_le_inv_height x E hη) (abs_nonneg _)
  have hAS : (∫ x, A x^2) ≤ C * ∫ x, A x := by
    rw [← integral_const_mul]
    refine integral_mono hA2 (hAI.const_mul C) fun x => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)
  have hQ : ‖goeSemicircleWeightedStieltjes f E η‖ ≤ Real.pi⁻¹ * ∫ x, A x * R x := by
    rw [goeSemicircleWeightedStieltjes, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hAR.const_mul _) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (semicircleDensity_nonneg x)]
    change (semicircleDensity x * A x) * R x ≤ Real.pi⁻¹ * (A x * R x)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (semicircleDensity_le_inv_pi x)
      (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
    (show 0 ≤ᵐ[volume] A from ae_of_all _ fun _ => abs_nonneg _)
    (show 0 ≤ᵐ[volume] R from ae_of_all _ fun _ => norm_nonneg _)
    (by simpa only [ENNReal.ofReal_ofNat] using (memLp_two_iff_integrable_sq hAc.aestronglyMeasurable).2 hA2)
    (by simpa only [ENNReal.ofReal_ofNat] using (memLp_two_iff_integrable_sq hRc.aestronglyMeasurable).2 hR2)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, hRmass] at hH
  calc
    _ ≤ _ := hQ
    _ ≤ Real.pi⁻¹ * (Real.sqrt (∫ x, A x^2) * Real.sqrt (Real.pi / |η|)) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hAS)
        (Real.sqrt_nonneg _)) (inv_nonneg.mpr Real.pi_pos.le)

end LevyProbe
