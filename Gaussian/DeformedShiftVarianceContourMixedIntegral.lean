module

public import Gaussian.DeformedShiftVarianceContourMixedCutoff

/-! The mixed lower horizontal pairing is approximated by the simple
physical pole on the inner window with an order-one error. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

theorem norm_deformedShiftVarianceContourMixedIntegral_add_innerPole_le
    {t T a b c d ε C M : ℝ} (ht : 0 < t) (hC : 0 ≤ C) (hM : 0 ≤ M) (hε : ε ≠ 0)
    (hSub : Icc (-T) T ⊆ Icc a b)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hF : ∀ x ∈ Icc a b, ‖f x‖ ≤ M) (hSupp : ∀ y ∈ Icc c d, g y ≠ 0 → |y|+t ≤ T)
    {K : ℝ → ℝ → ℂ} (hK : ContinuousOn (uncurry K) (Icc a b ×ˢ Icc c d))
    (hNear : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      ‖K x y+(((x-y:ℝ):ℂ)+(ε:ℂ)*Complex.I)⁻¹‖ ≤ C/t)
    (hFar : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      t ≤ |x-y| → ‖K x y‖ ≤ C*Real.sqrt t/(|x-y| * Real.sqrt |x-y|)) :
    ‖(∫ y in Icc c d, ∫ x in Icc a b, f x*g y*K x y)+
      (∫ y in Icc c d, ∫ x in Icc (-T) T, f x*g y*(((x-y:ℝ):ℂ)+(ε:ℂ)*Complex.I)⁻¹)‖ ≤
      M*(6*C+2*T/t)*(∫ y in Icc c d, ‖g y‖) := by
  let S := Icc a b
  let U := Icc (-T) T
  let V := Icc c d
  let μ := (volume : Measure ℝ).restrict S
  let ν := (volume : Measure ℝ).restrict V
  let μ' := (volume : Measure ℝ).restrict U
  let P (x y : ℝ) := (((x-y:ℝ):ℂ)+(ε:ℂ)*Complex.I)⁻¹
  let F (x y : ℝ) := f x*g y*K x y
  let G (x y : ℝ) := f x*g y*P x y
  have hP : Continuous (uncurry P) := by
    have hC : Continuous (fun p : ℝ × ℝ => (((p.1-p.2:ℝ):ℂ)+(ε:ℂ)*Complex.I)) := by fun_prop
    exact hC.inv₀ (fun _ h => hε (by simpa [Complex.mul_im] using congrArg Complex.im h))
  have hFG : Continuous (fun p : ℝ × ℝ => f p.1*g p.2) :=
    (hf.comp continuous_fst).mul (hg.comp continuous_snd)
  have hFK : ContinuousOn (uncurry F) (S ×ˢ V) := hFG.continuousOn.mul hK
  have hPG : Continuous (uncurry G) := hFG.mul hP
  have hFI : Integrable (uncurry F) (μ.prod ν) := by
    dsimp only [μ,ν]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hFK.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hGI : Integrable (uncurry G) (μ'.prod ν) := by
    dsimp only [μ',ν]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hPG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hYF : Integrable (fun y => ∫ x, F x y ∂μ) ν :=
    MeasureTheory.Integrable.integral_prod_right hFI
  have hYG : Integrable (fun y => ∫ x, G x y ∂μ') ν :=
    MeasureTheory.Integrable.integral_prod_right hGI
  have hNorm (y : ℝ) (hy : y ∈ V) :
      ‖(∫ x, F x y ∂μ)+(∫ x, G x y ∂μ')‖ ≤ M*(6*C+2*T/t)*‖g y‖ := by
    by_cases hZero : g y = 0
    · simp [F,G,hZero]
    let E (x : ℝ) := K x y+U.indicator (fun v => P v y) x
    have hSlice : ContinuousOn (fun x => K x y) S :=
      hK.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hy⟩)
    have hFInt : Integrable (fun x => F x y) μ :=
      (hFK.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hx => ⟨hx,hy⟩)).integrableOn_compact isCompact_Icc
    have hGInt : Integrable (fun x => U.indicator (fun v => G v y) x) μ :=
      ((integrable_indicator_iff measurableSet_Icc).2
        ((hPG.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
          (isCompact_Icc : IsCompact U))).integrableOn
    have hEI : Integrable E μ := (hSlice.integrableOn_compact isCompact_Icc).add
      ((integrable_indicator_iff measurableSet_Icc).2
        ((hP.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
          (isCompact_Icc : IsCompact U))).integrableOn
    have hPair :
        (∫ x, F x y ∂μ)+(∫ x, G x y ∂μ') = ∫ x, f x*g y*E x ∂μ := by
      have hGI' : (∫ x, U.indicator (fun v => G v y) x ∂μ) = ∫ x, G x y ∂μ' := by
        rw [integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
          inter_eq_left.mpr hSub]
      rw [← hGI',← integral_add hFInt hGInt]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ U <;> simp [E,F,G,hx,mul_add]
    rw [hPair]
    have hS := integral_norm_deformedShiftVarianceContourMixedCutoff_le ht hC hε
      (hSupp y hy hZero) hSlice (fun x hx => hNear x hx y hy) (fun x hx => hFar x hx y hy)
    have hInt : Integrable (fun x => f x*g y*E x) μ := by
      apply (hFInt.add hGInt).congr
      filter_upwards with x
      by_cases hx : x ∈ U <;> simp [E,F,G,hx,mul_add]
    calc
      _ ≤ ∫ x, ‖f x*g y*E x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (M*‖g y‖)*‖E x‖ ∂μ := by
        apply setIntegral_mono_on hInt.norm (hEI.norm.const_mul _) measurableSet_Icc
        intro x hx
        rw [norm_mul,norm_mul]
        gcongr
        exact hF x hx
      _ ≤ _ := by
        rw [integral_const_mul,show M*(6*C+2*T/t)*‖g y‖ = (M*‖g y‖)*(6*C+2*T/t) by ring]
        exact mul_le_mul_of_nonneg_left hS (mul_nonneg hM (norm_nonneg _))
  change ‖(∫ y, (∫ x, F x y ∂μ) ∂ν)+(∫ y, (∫ x, G x y ∂μ') ∂ν)‖ ≤ _
  rw [← integral_add hYF hYG]
  calc
    _ ≤ ∫ y, ‖(∫ x, F x y ∂μ)+(∫ x, G x y ∂μ')‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (M*(6*C+2*T/t))*‖g y‖ ∂ν := by
      have hGi : Integrable (fun y => ‖g y‖) ν := hg.norm.continuousOn.integrableOn_compact isCompact_Icc
      apply integral_mono_ae (hYF.add hYG).norm (hGi.const_mul _)
      filter_upwards [ae_restrict_mem (show MeasurableSet V from measurableSet_Icc)] with y hy
      exact hNorm y hy
    _ = _ := integral_const_mul _ _

end LevyProbe
