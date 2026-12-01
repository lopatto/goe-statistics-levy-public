module

public import Gaussian.FreeSpectralMeasureHolomorphic
public import Gaussian.AffineSpectralMeasure

/-! The positive-height physical transform is Lipschitz in time and affine starting positions. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace LevyProbe

/-- A joint affine displacement and variance-time difference has a
uniform positive-height modulus, also when one time is zero. -/
theorem norm_affineFreeSpectralMeasureStieltjes_sub_le_of_time_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    {D : ℝ} (hD₀ : 0 ≤ D) (hD : ∀ᵐ x ∂μ, |speed x| ≤ D)
    {z : ℂ} (hz : 0 < z.im) {a b s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    let ν := fun α => μ.map (affineSpectralPosition base speed α)
    ‖freeSpectralMeasureStieltjes (ν a) s z-freeSpectralMeasureStieltjes (ν b) t z‖ ≤
      ((t-s)/z.im+D*|a-b|)/z.im^2 := by
  intro ν
  let m := fun α τ => freeSpectralMeasureStieltjes (ν α) τ z
  let w : ℝ → ℝ → ℂ := fun α τ => z+(τ : ℂ)*m α τ
  let f : ℝ → ℝ → X → ℂ := fun α τ => affineSpectralKernel base speed α (w α τ)
  let η := z.im
  let C := (t-s)/η+D*|a-b|
  let _ : ∀ α, IsProbabilityMeasure (ν α) := fun α =>
    ⟨by rw [Measure.map_apply (measurable_affineSpectralPosition hBase hSpeed α)
      MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have ht : 0 ≤ t := hs.trans hst
  have hη : 0 < η := hz
  have hData (α τ : ℝ) (hτ : 0 ≤ τ) :
      0 < (w α τ).im ∧ spectralMeasureStieltjes (ν α) (w α τ) = m α τ ∧
      (m α τ).im/(w α τ).im ≤ (η^2+τ)⁻¹ := by
    obtain ⟨hm,hM⟩ := freeSpectralMeasureStieltjes_spec (ν α) hτ hz
    have hAdd : (w α τ).im = η+τ*(m α τ).im := by
      simp only [w,η,Complex.add_im,Complex.im_ofReal_mul]
    have hY : 0 < (w α τ).im := by rw [hAdd]; exact add_pos_of_pos_of_nonneg hη (mul_nonneg hτ hm.le)
    refine ⟨hY,hM,?_⟩
    have hNorm := norm_freeSpectralMeasureStieltjes_le_inv_height (ν α) hτ hz
    have hSq := mul_le_mul_of_nonneg_left ((Complex.im_le_norm _).trans hNorm) (sq_nonneg η)
    change η^2*(m α τ).im ≤ η^2*η⁻¹ at hSq
    rw [show η^2*η⁻¹ = η by field_simp [hη.ne']] at hSq
    rw [← one_div,div_le_div_iff₀ hY (add_pos_of_pos_of_nonneg (sq_pos_of_pos hη) hτ),one_mul,hAdd]
    nlinarith only [hSq]
  obtain ⟨hY₁,hFix₁,hR₁⟩ := hData a s hs
  obtain ⟨hY₂,hFix₂,hR₂⟩ := hData b t ht
  have hVal (α τ : ℝ) (hY : 0 < (w α τ).im)
      (hFix : spectralMeasureStieltjes (ν α) (w α τ) = m α τ) :
      (∫ x, ‖f α τ x‖^2 ∂μ) = (m α τ).im/(w α τ).im := by
    rw [← hFix,← integral_norm_spectralCauchyKernel_sq (ν α) hY]
    symm
    exact integral_map (measurable_affineSpectralPosition hBase hSpeed α).aemeasurable
      ((continuous_spectralCauchyKernel hY).norm.pow 2).aestronglyMeasurable
  have hLp (α τ : ℝ) (hY : 0 < (w α τ).im) : MemLp (fun x => ‖f α τ x‖) (ENNReal.ofReal 2) μ := by
    refine MemLp.of_bound (measurable_affineSpectralKernel hBase hSpeed α hY).norm.aestronglyMeasurable
      (w α τ).im⁻¹ (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_affineSpectralKernel_le base speed α hY x
  let g := fun x => ‖f a s x‖*‖f b t x‖
  have hProd := integral_mul_le_Lp_mul_Lq_of_nonneg (show (2 : ℝ).HolderConjugate 2 by
    norm_num [Real.holderConjugate_iff]) (ae_of_all _ fun _ => norm_nonneg _)
      (ae_of_all _ fun _ => norm_nonneg _) (hLp a s hY₁) (hLp b t hY₂)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at hProd
  change (∫ x, g x ∂μ) ≤ Real.sqrt (∫ x, ‖f a s x‖^2 ∂μ)*Real.sqrt (∫ x, ‖f b t x‖^2 ∂μ) at hProd
  rw [hVal a s hY₁ hFix₁,hVal b t hY₂ hFix₂] at hProd
  have hT := (inv_anti₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos hη) hs)
    (show η^2+s ≤ η^2+t from add_le_add le_rfl hst))
  have hR : (∫ x, g x ∂μ) ≤ (η^2+s)⁻¹ := by
    refine hProd.trans (le_trans (mul_le_mul (Real.sqrt_le_sqrt hR₁)
      (Real.sqrt_le_sqrt (hR₂.trans hT)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_)
    rw [Real.mul_self_sqrt (by positivity : 0 ≤ (η^2+s)⁻¹)]
  have hW : ‖w a s-w b t‖ ≤ s*‖m a s-m b t‖+(t-s)/η := by
    have he : w a s-w b t = (s : ℂ)*(m a s-m b t)+((s-t : ℝ):ℂ)*m b t := by unfold w; push_cast; ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_of_nonneg hs,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hst),neg_sub,div_eq_mul_inv]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (norm_freeSpectralMeasureStieltjes_le_inv_height (ν b) ht hz) (sub_nonneg.mpr hst))
  have hNon : 0 ≤ s*‖m a s-m b t‖+C := by unfold C; positivity
  have hDom : ∀ᵐ x ∂μ, ‖f a s x-f b t x‖ ≤ (s*‖m a s-m b t‖+C)*g x := by
    apply hD.mono
    intro x hx
    rw [show f a s x-f b t x =
      (w a s-w b t-((a-b : ℝ):ℂ)*(speed x:ℂ))*(f a s x*f b t x) from
        affineSpectralKernel_sub base speed a b hY₁ hY₂ x,norm_mul,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    have hδ := mul_le_mul_of_nonneg_left hx (abs_nonneg (a-b))
    unfold C
    linarith only [hW,hδ]
  have hG : Integrable g μ := by
    apply Integrable.of_bound ((measurable_affineSpectralKernel hBase hSpeed a hY₁).norm.mul
      (measurable_affineSpectralKernel hBase hSpeed b hY₂).norm).aestronglyMeasurable
      ((w a s).im⁻¹*(w b t).im⁻¹)
    apply ae_of_all
    intro x
    change ‖‖f a s x‖*‖f b t x‖‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (norm_affineSpectralKernel_le base speed a hY₁ x)
      (norm_affineSpectralKernel_le base speed b hY₂ x) (norm_nonneg _) (by positivity)
  have h₁ := integrable_affineSpectralKernel μ hBase hSpeed a hY₁
  have h₂ := integrable_affineSpectralKernel μ hBase hSpeed b hY₂
  have hChange : m a s-m b t = ∫ x, f a s x-f b t x ∂μ := by
    rw [← hFix₁,← hFix₂,spectralMeasureStieltjes_map_affine μ hBase hSpeed a hY₁,
      spectralMeasureStieltjes_map_affine μ hBase hSpeed b hY₂,integral_sub h₁ h₂]
  have hB : ‖m a s-m b t‖ ≤ (s*‖m a s-m b t‖+C)*(η^2+s)⁻¹ := by
    nth_rw 1 [hChange]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (h₁.sub h₂).norm
      (hG.const_mul _) hDom).trans ?_)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hR hNon
  rw [← div_eq_mul_inv,le_div_iff₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos hη) hs)] at hB
  change ‖m a s-m b t‖ ≤ C/η^2
  exact (le_div_iff₀ (sq_pos_of_pos hη)).mpr (by nlinarith only [hB])

end LevyProbe
