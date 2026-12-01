module

public import Gaussian.FreeSpectralMeasureHolomorphic
public import Gaussian.PoissonHeightComparisons
public import Limiting.NevanlinnaNormalization

/-! The physical mixed reference branch is the transform of an actual probability law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The usual total-mass asymptotic of the exact positive Poisson kernel. -/
theorem tendsto_height_mul_im_spectralMeasureStieltjes (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun η : ℝ => η*(spectralMeasureStieltjes μ (Complex.I*(η : ℂ))).im) atTop (𝓝 1) := by
  let f := fun (η x : ℝ) => η^2/(x^2+η^2)
  have hLarge := eventually_gt_atTop (0 : ℝ)
  have hPt (x : ℝ) : Tendsto (fun η => f η x) atTop (𝓝 1) := by
    have hZ : Tendsto (fun η : ℝ => x^2/η^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
    have hV := (hZ.add_const 1).inv₀ (by norm_num : (0 : ℝ)+1 ≠ 0)
    simp only [zero_add,inv_one] at hV
    refine hV.congr' (hLarge.mono fun η hη => ?_)
    change (x^2/η^2+1)⁻¹ = η^2/(x^2+η^2)
    field_simp [hη.ne',show x^2+η^2 ≠ 0 from (by positivity : 0 < x^2+η^2).ne']
  have hL : Tendsto (fun η => ∫ x, f η x ∂μ) atTop (𝓝 (∫ _ : ℝ, (1 : ℝ) ∂μ)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (F := f)
      (f := fun _ => 1) (fun _ => 1) ?_ ?_ (integrable_const 1) ?_
    · apply hLarge.mono
      intro η hη
      exact ((continuous_const.div (by fun_prop) fun x =>
        (by positivity : 0 < x^2+η^2).ne') : Continuous (f η)).aestronglyMeasurable
    · apply hLarge.mono
      intro η hη
      exact ae_of_all _ fun x => by
        unfold f
        rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_one (by positivity)]
        exact le_add_of_nonneg_left (sq_nonneg x)
    · exact ae_of_all _ fun x => hPt x
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hL
  refine hL.congr' (hLarge.mono fun η hη => ?_)
  let z : ℂ := ⟨0,η⟩
  have hz : 0 < z.im := hη
  have hEq : Complex.I*(η : ℂ) = z := by apply Complex.ext <;> simp [z,Complex.mul_re,Complex.mul_im]
  change (∫ x, f η x ∂μ) = η*(spectralMeasureStieltjes μ (Complex.I*(η : ℂ))).im
  rw [hEq]
  have hIm := integral_im (integrable_spectralCauchyKernel μ hz)
  change (∫ x, (spectralCauchyKernel z x).im ∂μ) = (spectralMeasureStieltjes μ z).im at hIm
  rw [← hIm,← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only [f,z]
  rw [spectralCauchyKernel_im_mk,sub_zero]
  ring

/-- The physical law has the same total-mass asymptotic as the starting law. -/
theorem tendsto_height_mul_im_freeSpectralMeasureStieltjes (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun η : ℝ => η*(freeSpectralMeasureStieltjes μ t (Complex.I*(η : ℂ))).im)
      atTop (𝓝 1) := by
  let z := fun η : ℝ => Complex.I*(η : ℂ)
  let g := fun η : ℝ => η*((freeSpectralMeasureStieltjes μ t (z η)).im-
    (spectralMeasureStieltjes μ (z η)).im)
  have hSmall : Tendsto (fun η : ℝ => t/η^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
  have hErr : Tendsto g atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_zero_right,Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hSmall
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    let m := freeSpectralMeasureStieltjes μ t (z η)
    let w := z η+(t : ℂ)*m
    have hz : (z η).im = η := by simp [z,Complex.mul_im]
    obtain ⟨hm,hM⟩ := freeSpectralMeasureStieltjes_spec μ ht (hz ▸ hη)
    have hW : η ≤ w.im := by
      simp only [w,Complex.add_im,Complex.im_ofReal_mul,hz]
      exact le_add_of_nonneg_right (mul_nonneg ht hm.le)
    have hD := norm_spectralMeasureStieltjes_sub_le_inv_heights μ (hη.trans_le hW) (hz ▸ hη)
    have hMw : spectralMeasureStieltjes μ w = m := hM
    have hShift : ‖w-z η‖ ≤ t/η := by
      change ‖z η+(t : ℂ)*m-z η‖ ≤ _
      rw [add_sub_cancel_left,norm_mul,Complex.norm_of_nonneg ht,div_eq_mul_inv]
      have h := norm_freeSpectralMeasureStieltjes_le_inv_height μ ht (hz ▸ hη)
      rw [hz] at h
      exact mul_le_mul_of_nonneg_left h ht
    rw [hMw,hz] at hD
    have hEnd : ‖m-spectralMeasureStieltjes μ (z η)‖ ≤ (t/η)/(η^2) := by
      refine hD.trans ((div_le_div_of_nonneg_right hShift (mul_nonneg (hη.trans_le hW).le hη.le)).trans ?_)
      exact div_le_div_of_nonneg_left (div_nonneg ht hη.le) (sq_pos_of_pos hη)
        (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hW hη.le)
    change |η*(m.im-(spectralMeasureStieltjes μ (z η)).im)| ≤ _
    rw [abs_mul,abs_of_pos hη,← Complex.sub_im]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans hEnd) hη.le).trans_eq
      (by field_simp [hη.ne'])
  have hSum := (tendsto_height_mul_im_spectralMeasureStieltjes μ).add hErr
  simp only [add_zero] at hSum
  exact hSum.congr' (Eventually.of_forall fun η => by simp only [g,z,Pi.add_apply]; ring)

/-- The physical convolution transform is the Stieltjes transform
of a probability measure, for arbitrary starting probability measures. -/
theorem exists_probabilityMeasure_with_freeSpectralMeasureStieltjes (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∀ z : ℂ, 0 < z.im →
      freeSpectralMeasureStieltjes μ t z = spectralMeasureStieltjes ν z := by
  exact exists_probabilityMeasure_eq_resolventIntegral
    (fun z hz => (hasDerivAt_freeSpectralMeasureStieltjes μ ht hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (freeSpectralMeasureStieltjes_spec μ ht hz).1.le)
    (fun _ hz => norm_freeSpectralMeasureStieltjes_le_inv_height μ ht hz)
    (tendsto_height_mul_im_freeSpectralMeasureStieltjes μ ht)

end LevyProbe
