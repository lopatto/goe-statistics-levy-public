module

public import Gaussian.DeformedShiftVarianceContourNativeHorizontal
public import Gaussian.DeformedShiftVarianceContourEnvelope
public import Mathlib.MeasureTheory.Integral.Prod

/-! The same-sign lower horizontal variance terms have an order-one
bound from their near and far pointwise envelopes. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

theorem norm_deformedShiftVarianceContourHorizontalIntegral_le_of_slice_norm
    {a b c d M C : ℝ} (hM : 0 ≤ M) {f g : ℝ → ℂ} {K : ℝ → ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hK : ContinuousOn (uncurry K) (Icc a b ×ˢ Icc c d))
    (hfBound : ∀ x ∈ Icc a b, ‖f x‖ ≤ M)
    (hKBound : ∀ y ∈ Icc c d, (∫ x in Icc a b, ‖K x y‖) ≤ C) :
    ‖∫ y in Icc c d, ∫ x in Icc a b, f x*g y*K x y‖ ≤
      M*C*(∫ y in Icc c d, ‖g y‖) := by
  let S := Icc a b
  let T := Icc c d
  let μ := (volume : Measure ℝ).restrict S
  let ν := (volume : Measure ℝ).restrict T
  let F (x y : ℝ) := f x*g y*K x y
  have hF : ContinuousOn (uncurry F) (S ×ˢ T) :=
    (((hf.comp continuous_fst).mul (hg.comp continuous_snd)).continuousOn).mul hK
  have hFI : Integrable (uncurry F) (μ.prod ν) := by
    dsimp only [μ,ν]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hGI : Integrable (fun y => ∫ x, F x y ∂μ) ν :=
    MeasureTheory.Integrable.integral_prod_right hFI
  have hG : Integrable (fun y => ‖g y‖) ν := hg.norm.continuousOn.integrableOn_compact isCompact_Icc
  have hPoint (y : ℝ) (hy : y ∈ T) : ‖∫ x, F x y ∂μ‖ ≤ (M*C)*‖g y‖ := by
    have hKeep : MapsTo (fun x : ℝ => (x,y)) S (S ×ˢ T) := fun _ hx => ⟨hx,hy⟩
    have hFX : Integrable (fun x => F x y) μ :=
      (hF.comp (continuous_id.prodMk continuous_const).continuousOn hKeep).integrableOn_compact isCompact_Icc
    have hKX : Integrable (fun x => ‖K x y‖) μ :=
      ((hK.comp (continuous_id.prodMk continuous_const).continuousOn hKeep).norm).integrableOn_compact isCompact_Icc
    calc
      _ ≤ ∫ x, ‖F x y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (M*‖g y‖)*‖K x y‖ ∂μ := by
        apply setIntegral_mono_on hFX.norm (hKX.const_mul _) measurableSet_Icc
        intro x hx
        unfold F
        rw [norm_mul,norm_mul]
        gcongr
        exact hfBound x hx
      _ ≤ _ := by
        rw [integral_const_mul,show (M*C)*‖g y‖ = (M*‖g y‖)*C by ring]
        exact mul_le_mul_of_nonneg_left (hKBound y hy) (mul_nonneg hM (norm_nonneg _))
  change ‖∫ y, (∫ x, F x y ∂μ) ∂ν‖ ≤ _
  calc
    _ ≤ ∫ y, ‖∫ x, F x y ∂μ‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (M*C)*‖g y‖ ∂ν := by
      apply integral_mono_ae hGI.norm (hG.const_mul _)
      filter_upwards [ae_restrict_mem (show MeasurableSet T from measurableSet_Icc)] with y hy
      exact hPoint y hy
    _ = _ := integral_const_mul _ _

theorem norm_deformedShiftVarianceContourHorizontalIntegral_le_of_envelope
    {a b c d t M C : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (hC : 0 ≤ C)
    {f g : ℝ → ℂ} {K : ℝ → ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hK : ContinuousOn (uncurry K) (Icc a b ×ˢ Icc c d))
    (hfBound : ∀ x ∈ Icc a b, ‖f x‖ ≤ M)
    (hKBound : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      ‖K x y‖ ≤ C*deformedShiftVarianceContourEnvelope t (x-y)) :
    ‖∫ y in Icc c d, ∫ x in Icc a b, f x*g y*K x y‖ ≤
      M*(6*C)*(∫ y in Icc c d, ‖g y‖) := by
  apply norm_deformedShiftVarianceContourHorizontalIntegral_le_of_slice_norm hM hf hg hK hfBound
  intro y hy
  have hKX : IntegrableOn (fun x => K x y) (Icc a b) :=
    (hK.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hy⟩)).integrableOn_compact
      isCompact_Icc
  have hEnv : Integrable (fun x => deformedShiftVarianceContourEnvelope t (x-y)) := by
    simpa only [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ) (-y)).integrable_comp_of_integrable
        (integrable_deformedShiftVarianceContourEnvelope ht)
  calc
    _ ≤ ∫ x in Icc a b, C*deformedShiftVarianceContourEnvelope t (x-y) :=
      setIntegral_mono_on hKX.norm (hEnv.const_mul C).integrableOn measurableSet_Icc
        (fun x hx => hKBound x hx y hy)
    _ ≤ _ := by
      rw [integral_const_mul,mul_comm (6:ℝ) C]
      exact mul_le_mul_of_nonneg_left (integral_le_deformedShiftVarianceContourEnvelope_translate ht y) hC

theorem deformedShiftVarianceContourHorizontal_same_sign_pointwise_le
    {t C x y : ℝ} (ht : 0 < t) (hC : 0 ≤ C) {K : ℂ}
    (hNear : ‖K‖ ≤ C/t)
    (hFar : t ≤ |x-y| → ‖K‖ ≤ C*Real.sqrt t/(|x-y| * Real.sqrt |x-y|)) :
    ‖K‖ ≤ C*deformedShiftVarianceContourEnvelope t (x-y) := by
  rcases le_or_gt |x-y| t with h | h
  · rw [div_eq_mul_inv] at hNear
    exact hNear.trans (mul_le_mul_of_nonneg_left
      (inv_le_deformedShiftVarianceContourEnvelope_of_near h) hC)
  · rw [mul_div_assoc] at hFar
    exact (hFar h.le).trans (mul_le_mul_of_nonneg_left
      (inverse_power_le_deformedShiftVarianceContourEnvelope_of_far ht h) hC)

end LevyProbe
