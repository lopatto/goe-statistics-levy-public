module

public import Limiting.FixedPoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed

/-! High-height normalization of the physical Stieltjes transform. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

/-- The inverse-height bound for the physical Stieltjes transform. -/
theorem norm_stieltjes_le_inv_height {α : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {z : ℂ} (hz : 0 < z.im) : ‖stieltjes α z‖ ≤ z.im⁻¹ := by
  have hp : 0 < α / 2 := by linarith
  have hp₁ : α / 2 < 1 := by linarith
  let μ := positiveStableMeasure (α / 2)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_positiveStableMeasure hp hp₁
  let w := fixedPoint α z
  have hw := (fixedPoint_spec hα hα₂ hz).1
  have hI : Integrable (fun l => (stableDenominator (α / 2) z w l)⁻¹) μ := by
    simpa [Complex.cpow_neg_one] using
      (laplaceMoment_eq_integral_stableDenominator hp hp₁ zero_lt_one hz hw).1
  rw [stieltjes, norm_mul, Complex.norm_I, one_mul, psi_eq_integral_stableDenominator hα hα₂ hz hw]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hDom : ∀ᵐ l ∂μ, ‖(stableDenominator (α / 2) z w l)⁻¹‖ ≤ z.im⁻¹ := by
    filter_upwards [ae_nonneg_positiveStableMeasure hp hp₁] with l hl
    rw [norm_inv]
    exact inv_anti₀ hz ((im_le_stableDenominator_re hp hp₁.le hw hl).trans (Complex.re_le_norm _))
  simpa using integral_mono_ae hI.norm (integrable_const (z.im⁻¹)) hDom

private theorem norm_root_at_imaginaryHeight_le {α η : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    (hη : 0 < η) :
    ‖(fixedPoint α (Complex.I * (η : ℂ))) ^ (((α / 2)⁻¹ : ℝ) : ℂ)‖ ≤ η⁻¹ := by
  let p := α / 2
  let z := Complex.I * (η : ℂ)
  let w := fixedPoint α z
  have hp : 0 < p := by dsimp [p]; linarith
  have hp₁ : p < 1 := by dsimp [p]; linarith
  have hZ : z.im = η := by simp [z]
  have hz : 0 < z.im := hZ ▸ hη
  have hw := fixedPoint_spec hα hα₂ hz
  have hNorm : ‖w‖ ≤ η ^ (-p) := by
    have h := norm_phi_le hα hα₂ hz (sector_re_nonneg hp₁.le hw.1)
    rw [hw.2, hZ] at h
    exact h
  rw [Complex.norm_cpow_real]
  calc
    ‖w‖ ^ p⁻¹ ≤ (η ^ (-p)) ^ p⁻¹ := Real.rpow_le_rpow (norm_nonneg _) hNorm (inv_nonneg.mpr hp.le)
    _ = η⁻¹ := by rw [← Real.rpow_mul hη.le, neg_mul, mul_inv_cancel₀ hp.ne', Real.rpow_neg_one]

/-- `stieltjespsi`: the asymptotic normalization at infinite spectral height. -/
theorem tendsto_imaginaryHeight_mul_stieltjes {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) :
    Tendsto (fun η : ℝ => (Complex.I * (η : ℂ)) * stieltjes α (Complex.I * (η : ℂ)))
      atTop (𝓝 (-1 : ℂ)) := by
  let p := α / 2
  let μ := positiveStableMeasure p
  let z (η : ℝ) := Complex.I * (η : ℂ)
  let w (η : ℝ) := fixedPoint α (z η)
  let u (η : ℝ) := (w η) ^ ((p⁻¹ : ℝ) : ℂ)
  let f (η l : ℝ) := (η : ℂ) * (stableDenominator p (z η) (w η) l)⁻¹
  have hp : 0 < p := by dsimp [p]; linarith
  have hp₁ : p < 1 := by dsimp [p]; linarith
  let : IsProbabilityMeasure μ := isProbabilityMeasure_positiveStableMeasure hp hp₁
  have hZ (η : ℝ) : (z η).im = η := by simp [z]
  have hη : ∀ᶠ η : ℝ in atTop, 0 < η := eventually_gt_atTop 0
  have hD (η l : ℝ) : stableDenominator p (z η) (w η) l = (η : ℂ) + (l : ℂ) * u η := by
    unfold stableDenominator z u
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hF (l : ℝ) : Tendsto (fun η => f η l) atTop (𝓝 1) := by
    have hInv : Tendsto (fun η : ℝ => η⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h0 : Tendsto (fun η : ℝ => |l| * (η⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using (hInv.pow 2).const_mul |l|
    have ht : Tendsto (fun η => (l : ℂ) * u η / (η : ℂ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [hη] with η hη'
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_of_nonneg hη'.le]
      calc
        _ ≤ (|l| * η⁻¹) / η := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_root_at_imaginaryHeight_le hα hα₂ hη') (abs_nonneg _)) hη'.le
        _ = _ := by ring
    have hInvSum : Tendsto (fun η => (1 + (l : ℂ) * u η / (η : ℂ))⁻¹) atTop (𝓝 1) := by
      simpa using (ht.const_add (1 : ℂ)).inv₀ (by norm_num : (1 : ℂ) + 0 ≠ 0)
    apply hInvSum.congr'
    filter_upwards [hη] with η hη'
    have he : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη'.ne'
    have hFactor : (η : ℂ) + (l : ℂ) * u η =
        (1 + (l : ℂ) * u η / (η : ℂ)) * (η : ℂ) := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ he]
    unfold f
    rw [hD, hFactor, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ he, one_mul]
  have hThen : Tendsto (fun η => ∫ l, f η l ∂μ) atTop (𝓝 (1 : ℂ)) := by
    have h : Tendsto (fun η => ∫ l, f η l ∂μ) atTop (𝓝 (∫ _ : ℝ, (1 : ℂ) ∂μ)) := by
      apply tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
        (F := f) (f := fun _ => (1 : ℂ)) (fun _ => (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
      · refine Eventually.of_forall fun η => Measurable.aestronglyMeasurable ?_
        unfold f stableDenominator
        fun_prop
      · filter_upwards [hη] with η hη'
        filter_upwards [ae_nonneg_positiveStableMeasure hp hp₁] with l hl
        have hzI : 0 < (z η).im := by rwa [hZ]
        have hw := (fixedPoint_spec hα hα₂ hzI).1
        have hnn : η ≤ ‖stableDenominator p (z η) (w η) l‖ := by
          have h := (im_le_stableDenominator_re hp hp₁.le (z := z η) hw hl).trans (Complex.re_le_norm _)
          rwa [hZ] at h
        change ‖(η : ℂ) * (stableDenominator p (z η) (w η) l)⁻¹‖ ≤ 1
        rw [norm_mul, norm_inv, Complex.norm_of_nonneg hη'.le, ← div_eq_mul_inv]
        exact (div_le_one (hη'.trans_le hnn)).mpr hnn
      · exact ae_of_all _ hF
    simpa using h
  apply hThen.neg.congr'
  filter_upwards [hη] with η hη'
  have hzI : 0 < (z η).im := by rwa [hZ]
  have hw := (fixedPoint_spec hα hα₂ hzI).1
  unfold f
  rw [integral_const_mul]
  change -((η : ℂ) * ∫ l, (stableDenominator p (z η) (w η) l)⁻¹ ∂μ) = z η * stieltjes α (z η)
  rw [← psi_eq_integral_stableDenominator hα hα₂ hzI hw, stieltjes]
  change -((η : ℂ) * psi α (z η) (w η)) =
    (Complex.I * (η : ℂ)) * (Complex.I * psi α (z η) (w η))
  calc
    _ = (Complex.I * Complex.I) * ((η : ℂ) * psi α (z η) (w η)) := by rw [Complex.I_mul_I, neg_one_mul]
    _ = _ := by ring

theorem tendsto_height_mul_im_stieltjes {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) :
    Tendsto (fun η : ℝ => η * (stieltjes α (Complex.I * (η : ℂ))).im) atTop (𝓝 1) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_imaginaryHeight_mul_stieltjes hα hα₂)
  simpa only [Function.comp_def, Complex.mul_re, Complex.I_mul_re, Complex.I_mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, neg_zero, zero_mul,
    mul_zero, sub_zero, zero_sub, Complex.neg_re,
    Complex.one_re, neg_neg] using h.neg

end LevyProbe
