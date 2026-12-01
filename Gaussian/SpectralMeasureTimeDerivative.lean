module

public import Gaussian.AffineSpectralDerivative
public import Gaussian.SpectralMeasureStability

/-! The physical Stieltjes derivative in variance time for a general starting law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- A continuous physical branch differentiates in variance time, with the
same scalar stability factor as in the fixed-time energy equation. -/
theorem hasDerivWithinAt_freeSpectralMeasure_time
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {s : Set ℝ} {a : ℝ}
    (ha : a ∈ s) (ha₀ : 0 < a) {z m : ℝ → ℂ} {z' : ℂ}
    (hZ : HasDerivWithinAt z z' s a) (hM : ContinuousWithinAt m s a)
    (hExternal : 0 ≤ (z a).im) (hHeight : 0 < (z a+(a : ℂ)*m a).im)
    (hFixed : ∀ b ∈ s, m b = spectralMeasureStieltjes μ (z b+(b : ℂ)*m b)) :
    let w := z a+(a : ℂ)*m a
    let K := ∫ x, (spectralCauchyKernel w x)^2 ∂μ
    HasDerivWithinAt m (((z'+m a)*K)/(1-(a : ℂ)*K)) s a := by
  intro w₀ K
  let w := fun b : ℝ => z b+(b : ℂ)*m b
  let k := fun b => ∫ x, spectralCauchyKernel (w b) x*spectralCauchyKernel (w a) x ∂μ
  let den := fun b => (1 : ℂ)-(a : ℂ)*k b
  have hw : 0 < (w a).im := hHeight
  have hK : k a = K := by simp only [k,K,w,w₀,pow_two]
  have hDen : den a ≠ 0 := by
    change (1 : ℂ)-(a : ℂ)*k a ≠ 0
    rw [hK]
    exact subordination_denominator_ne_zero μ hExternal ha₀ hHeight rfl (hFixed a ha)
  have hW : ContinuousWithinAt w s a :=
    hZ.continuousWithinAt.add (Complex.continuous_ofReal.continuousWithinAt.mul hM)
  have hk : ContinuousWithinAt k s a := by
    simpa only [k,affineSpectralKernel,affineSpectralPosition,id_eq,mul_zero,add_zero,one_mul] using
      continuousWithinAt_affineSpectralProductIntegral μ (base := id) (speed := fun _ : ℝ => 0)
        measurable_id measurable_const (q := fun _ => (1 : ℂ)) measurable_const
        (Q := 1) (ae_of_all _ fun _ => by simp) hW hw
  have hDC : ContinuousWithinAt den s a := continuousWithinAt_const.sub (continuousWithinAt_const.mul hk)
  let l := 𝓝[s \ {a}] a
  have hLe : l ≤ 𝓝[s] a := nhdsWithin_mono _ sdiff_subset
  have hS₀ : Tendsto (slope z a) l (𝓝 z') := hasDerivWithinAt_iff_tendsto_slope.mp hZ
  have hLim : Tendsto (fun b => (slope z a b+m b)*k b/den b) l
      (𝓝 (((z'+m a)*K)/(1-(a : ℂ)*K))) := by
    have h := ((hS₀.add (hM.mono_left hLe)).mul (hk.mono_left hLe)).div
      (hDC.mono_left hLe) hDen
    have h' : Tendsto (fun b => (slope z a b+m b)*k b/den b) l
        (𝓝 (((z'+m a)*k a)/den a)) := h.congr' (Eventually.of_forall fun _ => rfl)
    simpa only [den,hK] using h'
  have hNear : ∀ᶠ b in l, 0 < (w b).im :=
    ((Complex.continuous_im.continuousAt.comp_continuousWithinAt hW).eventually
      (lt_mem_nhds hw)).filter_mono hLe
  have hNe : ∀ᶠ b in l, den b ≠ 0 :=
    (hDC.eventually (IsOpen.mem_nhds isOpen_ne hDen)).filter_mono hLe
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply hLim.congr'
  filter_upwards [hNear,hNe,self_mem_nhdsWithin (s := s \ {a}) (a := a)]
    with b hb hden hba
  have hB : ((b-a : ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (sub_ne_zero.mpr (show b ≠ a from hba.2))
  have hSt := spectralMeasureStieltjes_sub_eq_mul_integral_product μ hb hw
  change spectralMeasureStieltjes μ (w b)-spectralMeasureStieltjes μ (w a) =
    (w b-w a)*k b at hSt
  rw [← hFixed b hba.1,← hFixed a ha] at hSt
  have hEq : (m b-m a)*den b = (z b-z a+((b-a : ℝ):ℂ)*m b)*k b := by
    unfold w den at *
    push_cast
    linear_combination hSt
  symm
  apply (eq_div_iff hden).mpr
  simp only [slope_def_module,RCLike.real_smul_eq_coe_mul,RCLike.ofReal_inv]
  rw [mul_assoc,hEq,← mul_assoc,mul_add]
  have hE : (((b-a : ℝ):ℂ)⁻¹)*(((b-a : ℝ):ℂ)*m b) = m b := by
    rw [← mul_assoc,inv_mul_cancel₀ hB,one_mul]
  congr 2

end LevyProbe
