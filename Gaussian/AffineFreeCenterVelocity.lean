module

public import Gaussian.SpectralMeasureFreeCDF
public import Gaussian.ParametricQuantileContinuity
public import Gaussian.SpectralMeasurePoissonMass

/-! Label derivative of the physical center and its real Stieltjes drift. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- A bounded affine pole speed has a bounded Poisson-weighted mean. -/
theorem abs_im_integral_weighted_affineSpectralKernel_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    {D : ℝ} (hD : ∀ᵐ x ∂μ, |speed x| ≤ D) (a : ℝ) {w : ℂ} (hw : 0 < w.im) :
    |(∫ x, (speed x:ℂ)*affineSpectralKernel base speed a w x ∂μ).im| ≤
      D*(spectralMeasureStieltjes (μ.map (affineSpectralPosition base speed a)) w).im := by
  let f := affineSpectralKernel base speed a w
  have hF : Integrable f μ := integrable_affineSpectralKernel μ hBase hSpeed a hw
  have hSp : Integrable (fun x => (speed x:ℂ)*f x) μ := by
    refine Integrable.of_bound ((Complex.continuous_ofReal.measurable.comp hSpeed).mul
      (measurable_affineSpectralKernel hBase hSpeed a hw)).aestronglyMeasurable
      (D*w.im⁻¹) (hD.mono fun x hx => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hx (norm_affineSpectralKernel_le base speed a hw x)
      (norm_nonneg _) ((abs_nonneg _).trans hx)
  have hImF : Integrable (fun x => (f x).im) μ := Complex.imCLM.integrable_comp hF
  have hImSp : Integrable (fun x => ((speed x:ℂ)*f x).im) μ :=
    Complex.imCLM.integrable_comp hSp
  have heF : (∫ x, (f x).im ∂μ) = (∫ x, f x ∂μ).im := integral_im hF
  have heSp : (∫ x, ((speed x:ℂ)*f x).im ∂μ) = (∫ x, (speed x:ℂ)*f x ∂μ).im :=
    integral_im hSp
  rw [spectralMeasureStieltjes_map_affine μ hBase hSpeed a hw,← heF,← heSp,← integral_const_mul]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae hImSp.norm (hImF.const_mul D) (hD.mono fun x hx => ?_))
  dsimp
  have hf : 0 ≤ (f x).im := im_spectralCauchyKernel_nonneg hw.le _
  rw [Complex.im_ofReal_mul,abs_mul,abs_of_nonneg hf]
  exact mul_le_mul_of_nonneg_right hx hf

/-- On any interior physical branch, the center label derivative is a
Poisson average of the starting displacements. The real Stieltjes drift
then differentiates with the same scalar stability denominator. -/
theorem hasDerivWithinAt_affineFreeCenter_and_drift
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    {D : ℝ} (hD : ∀ᵐ x ∂μ, |speed x| ≤ D)
    {s : Set ℝ} {lo hi a t : ℝ} (ha : a ∈ s) (ht : 0 < t)
    {E : ℝ → ℝ} {m : ℝ → ℝ → ℂ}
    (hWindow : ∀ b ∈ s, E b ∈ Ioo lo hi)
    (hC : ContinuousOn (fun p : ℝ × ℝ => m p.1 p.2) (s ×ˢ Ioo lo hi))
    (hM : ∀ b ∈ s, ∀ e ∈ Ioo lo hi, 0 < (m b e).im ∧
      m b e = spectralMeasureStieltjes (μ.map (affineSpectralPosition base speed b))
        ((e : ℂ)+(t : ℂ)*m b e))
    (hRank : ∀ b ∈ s, affineFreeCDFAt μ base speed t b (E b : ℂ) (m b (E b)) =
      affineFreeCDFAt μ base speed t a (E a : ℂ) (m a (E a))) :
    let f := affineSpectralKernel base speed a ((E a : ℂ)+(t : ℂ)*m a (E a))
    let v := (∫ x, (speed x:ℂ)*f x ∂μ).im/(m a (E a)).im
    let K := ∫ x, (f x)^2 ∂μ
    let L := ∫ x, (speed x:ℂ)*(f x)^2 ∂μ
    HasDerivWithinAt E v s a ∧ |v| ≤ D ∧
      HasDerivWithinAt (fun b => (m b (E b)).re)
        ((((v:ℂ)*K-L)/(1-(t : ℂ)*K)).re) s a := by
  intro f v K L
  let F := fun (b e : ℝ) => affineFreeCDFAt μ base speed t b (e : ℂ) (m b e)
  let d := fun (b e : ℝ) => (m b e).im/Real.pi
  have hEa := hWindow a ha
  have hy := (hM a ha (E a) hEa).1
  have hY (b e : ℝ) (hb : b ∈ s) (he : e ∈ Ioo lo hi) :
      0 < ((e : ℂ)+(t : ℂ)*m b e).im := by
    rw [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
    exact mul_pos ht (hM b hb e he).1
  have hCL (b : ℝ) (hb : b ∈ s) (e : ℝ) (he : e ∈ Ioo lo hi) :
      ContinuousWithinAt (m b) (Ioo lo hi) e := by
    have hPair : ContinuousWithinAt (fun x : ℝ => (b,x)) (Ioo lo hi) e :=
      continuousWithinAt_const.prodMk continuousWithinAt_id
    exact (hC (b,e) ⟨hb,he⟩).comp hPair (fun _ hx => ⟨hb,hx⟩)
  have hLift (g : ℝ → ℝ) (hg : ContinuousWithinAt g s a)
      (hG : ∀ b ∈ s, g b ∈ Ioo lo hi) :
      ContinuousWithinAt (fun b => m b (g b)) s a := by
    have hPair : Tendsto (fun b : ℝ => (b,g b)) (𝓝[s] a) (𝓝 (a,g a)) :=
      continuousWithinAt_id.prodMk hg
    have hMaps : ∀ᶠ b in 𝓝[s] a, (b,g b) ∈ s ×ˢ Ioo lo hi :=
      Filter.mem_of_superset self_mem_nhdsWithin (fun b hb => ⟨hb,hG b hb⟩)
    have hT := tendsto_nhdsWithin_iff.mpr ⟨hPair,hMaps⟩
    exact (hC (a,g a) ⟨ha,hG a ha⟩).tendsto.comp hT
  have hCA : ContinuousWithinAt (fun b => m b (E a)) s a :=
    hLift (fun _ => E a) continuousWithinAt_const (fun _ _ => hEa)
  have hSpatial (b : ℝ) (hb : b ∈ s) (e : ℝ) (he : e ∈ Ioo lo hi) :
      HasDerivAt (F b) (d b e) e := by
    let ν := μ.map (affineSpectralPosition base speed b)
    let _ : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.map_apply (measurable_affineSpectralPosition hBase hSpeed b)
        MeasurableSet.univ,preimage_univ,measure_univ]⟩
    have hResult := hasDerivAt_spectralMeasureFreeCDFAt_real ν he (isOpen_Ioo.mem_nhds he)
      ht (hCL b hb e he) (hY b e hb he) (fun x hx => (hM b hb x hx).2)
    simpa only [F,d,affineFreeCDFAt_eq_spectralMeasureFreeCDFAt_map μ hBase hSpeed] using hResult
  have hDC : ContinuousWithinAt (fun p : ℝ × ℝ => d p.1 p.2) (s ×ˢ Ioo lo hi) (a,E a) :=
    (Complex.continuous_im.continuousAt.comp_continuousWithinAt (hC (a,E a) ⟨ha,hEa⟩)).div_const _
  have hStrict (b : ℝ) (hb : b ∈ s) : StrictMonoOn (F b) (Ioo lo hi) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo lo hi)
      (fun e he => (hSpatial b hb e he).continuousAt.continuousWithinAt)
    rw [isOpen_Ioo.interior_eq]
    intro e he
    rw [(hSpatial b hb e he).deriv]
    exact div_pos (hM b hb e he).1 Real.pi_pos
  have hParameterContinuous (e : ℝ) (he : e ∈ Ioo lo hi) :
      ContinuousWithinAt (fun b => F b e) s a := by
    have hZ : HasDerivWithinAt (fun _ : ℝ => (e : ℂ)) 0 s a := hasDerivWithinAt_const _ _ _
    have hCfixed := hLift (fun _ => e) continuousWithinAt_const (fun _ _ => he)
    exact (hasDerivWithinAt_affineFreeCDFAt μ hBase hSpeed hD ha hZ hCfixed ht
      (by rw [Complex.ofReal_im]) (hY a e ha he)
      (fun b hb => (hM b hb e he).2)).continuousWithinAt
  have hE := continuousWithinAt_of_parametric_constant_level ha hWindow hStrict
    hParameterContinuous hRank
  have hExternalZero : HasDerivWithinAt (fun _ : ℝ => (E a : ℂ)) 0 s a := hasDerivWithinAt_const _ _ _
  have hAt := hasDerivWithinAt_affineFreeCDFAt μ hBase hSpeed hD ha hExternalZero hCA ht
    (by rw [Complex.ofReal_im]) (hY a (E a) ha hEa) (fun b hb => (hM b hb (E a) hEa).2)
  have hParameter : HasDerivWithinAt (fun b => F b (E a))
      (-(∫ x, (speed x:ℂ)*f x ∂μ).im/Real.pi) s a := by
    simpa only [F,f,zero_mul,zero_sub,Complex.neg_im] using hAt
  have hDer := hasDerivWithinAt_of_parametric_constant_level hEa hE hRank hParameter
    hSpatial hDC (div_ne_zero hy.ne' Real.pi_pos.ne')
  have hE' : HasDerivWithinAt E v s a := by
    convert hDer using 1
    unfold v d
    field_simp [hy.ne',Real.pi_pos.ne']
  have hVelocity : |v| ≤ D := by
    rw [show v = (∫ x, (speed x:ℂ)*f x ∂μ).im/(m a (E a)).im from rfl,
      abs_div,abs_of_pos hy]
    apply (div_le_iff₀ hy).mpr
    have hh := abs_im_integral_weighted_affineSpectralKernel_le μ hBase hSpeed hD a
      (hY a (E a) ha hEa)
    simpa only [f,← (hM a ha (E a) hEa).2] using hh
  refine ⟨hE',hVelocity,?_⟩
  let g := fun b => m b (E b)
  let w := (E a : ℂ)+(t : ℂ)*g a
  have hg : ContinuousWithinAt g s a := hLift E hE hWindow
  have hz : HasDerivWithinAt (fun b => (E b : ℂ)) (v : ℂ) s a :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt a hE'
  let ν := μ.map (affineSpectralPosition base speed a)
  have hφ := measurable_affineSpectralPosition hBase hSpeed a
  let _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hφ MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hw : 0 < w.im := hY a (E a) ha hEa
  have hDen := subordination_denominator_ne_zero ν (z := (E a : ℂ))
    (by rw [Complex.ofReal_im]) ht hw rfl (hM a ha (E a) hEa).2
  have hK : (∫ x, (spectralCauchyKernel w x)^2 ∂ν) = K :=
    integral_map hφ.aemeasurable ((continuous_spectralCauchyKernel hw).pow 2).aestronglyMeasurable
  rw [hK] at hDen
  have hDg := hasDerivWithinAt_stieltjes_of_affine_subordination μ hBase hSpeed hD ha hz hg
    (hY a (E a) ha hEa) (fun b hb => (hM b hb (E b) (hWindow b hb)).2) hDen
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt a hDg

end LevyProbe
