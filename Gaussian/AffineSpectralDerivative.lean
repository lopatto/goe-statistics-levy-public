module

public import Gaussian.AffineSpectralMeasure

/-! Differentiation in a label parameter with a positive internal spectral height. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The mixed resolvent product, including with a bounded label weight,
is continuous in the interpolating parameter and the internal argument. -/
theorem continuousWithinAt_affineSpectralProductIntegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {base speed : X → ℝ}
    (hBase : Measurable base) (hSpeed : Measurable speed)
    {q : X → ℂ} (hq : Measurable q) {Q : ℝ} (hQ : ∀ᵐ x ∂μ, ‖q x‖ ≤ Q)
    {w : ℝ → ℂ} {s : Set ℝ} {a : ℝ} (hW : ContinuousWithinAt w s a)
    (hPos : 0 < (w a).im) :
    ContinuousWithinAt (fun b => ∫ x, q x*(affineSpectralKernel base speed b (w b) x*
      affineSpectralKernel base speed a (w a) x) ∂μ) s a := by
  have hNear : ∀ᶠ b in 𝓝[s] a, (w a).im/2 < (w b).im :=
    (Complex.continuous_im.continuousAt.comp_continuousWithinAt hW).eventually
      (lt_mem_nhds (half_lt_self hPos))
  refine continuousWithinAt_of_dominated
    (bound := fun _ => Q*((((w a).im)/2)⁻¹*((w a).im)⁻¹)) ?_ ?_ (integrable_const _) ?_
  · exact hNear.mono fun b hb => (hq.mul ((measurable_affineSpectralKernel hBase hSpeed b
      ((half_pos hPos).trans hb)).mul
      (measurable_affineSpectralKernel hBase hSpeed a hPos))).aestronglyMeasurable
  · apply hNear.mono
    intro b hb
    apply hQ.mono
    intro x hx
    rw [norm_mul,norm_mul]
    have hNew := (norm_affineSpectralKernel_le base speed b ((half_pos hPos).trans hb) x).trans
      (inv_anti₀ (half_pos hPos) hb.le)
    exact mul_le_mul hx (mul_le_mul hNew (norm_affineSpectralKernel_le base speed a hPos x)
      (norm_nonneg _) (by positivity)) (by positivity) ((norm_nonneg _).trans hx)
  · apply ae_of_all
    intro x
    have hLoc : ContinuousWithinAt
        (fun b => ((affineSpectralPosition base speed b x : ℝ) : ℂ)) s a := by
      apply Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
      unfold affineSpectralPosition
      exact continuousWithinAt_const.add (continuousWithinAt_id.mul continuousWithinAt_const)
    have hOne : ContinuousWithinAt (fun b => affineSpectralKernel base speed b (w b) x) s a := by
      unfold affineSpectralKernel spectralCauchyKernel
      exact (hLoc.sub hW).inv₀ (pole_sub_ne_zero_of_im_pos hPos _)
    exact continuousWithinAt_const.mul (hOne.mul continuousWithinAt_const)

/-- Along a continuous physical branch with positive internal height and a
nonzero scalar stability factor, the derivative requires only the derivative
of the external argument and the bounded affine label displacement. -/
theorem hasDerivWithinAt_stieltjes_of_affine_subordination {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {base speed : X → ℝ}
    (hBase : Measurable base) (hSpeed : Measurable speed)
    {D : ℝ} (hBound : ∀ᵐ x ∂μ, |speed x| ≤ D)
    {s : Set ℝ} {a t : ℝ} (ha : a ∈ s) {z m : ℝ → ℂ} {z' : ℂ}
    (hZ : HasDerivWithinAt z z' s a) (hM : ContinuousWithinAt m s a)
    (hPos : 0 < (z a+(t : ℂ)*m a).im)
    (hFixed : ∀ b ∈ s, m b =
      spectralMeasureStieltjes (μ.map (affineSpectralPosition base speed b)) (z b+(t : ℂ)*m b))
    (hDen : (1 : ℂ)-(t : ℂ)*(∫ x, (affineSpectralKernel base speed a (z a+(t : ℂ)*m a) x)^2 ∂μ)
      ≠ 0) :
    let f := affineSpectralKernel base speed a (z a+(t : ℂ)*m a)
    let k := ∫ x, (f x)^2 ∂μ
    let l := ∫ x, (speed x:ℂ)*(f x)^2 ∂μ
    HasDerivWithinAt m ((z'*k-l)/(1-(t : ℂ)*k)) s a := by
  intro f K L
  let w := fun b => z b+(t : ℂ)*m b
  let k := fun b => ∫ x, affineSpectralKernel base speed b (w b) x*f x ∂μ
  let l := fun b => ∫ x, (speed x:ℂ)*(affineSpectralKernel base speed b (w b) x*f x) ∂μ
  let den := fun b => (1 : ℂ)-(t : ℂ)*k b
  have hW : ContinuousWithinAt w s a :=
    hZ.continuousWithinAt.add (continuousWithinAt_const.mul hM)
  have hK : k a = K := by simp only [k,K,w,f,pow_two]
  have hL : l a = L := by simp only [l,L,w,f,pow_two]
  have hD : den a ≠ 0 := by simpa only [den,hK,K,f] using hDen
  have hKC : ContinuousWithinAt k s a := by
    simpa only [k,one_mul] using
      continuousWithinAt_affineSpectralProductIntegral μ hBase hSpeed
        (q := fun _ => (1 : ℂ)) measurable_const (Q := 1) (ae_of_all _ fun _ => by simp) hW hPos
  have hLC : ContinuousWithinAt l s a :=
    continuousWithinAt_affineSpectralProductIntegral μ hBase hSpeed
      (q := fun x => (speed x : ℂ)) (Q := D)
      (Complex.continuous_ofReal.measurable.comp hSpeed)
      (hBound.mono fun _ hx => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx) hW hPos
  have hDC : ContinuousWithinAt den s a :=
    continuousWithinAt_const.sub (continuousWithinAt_const.mul hKC)
  have hLe : 𝓝[s \ {a}] a ≤ 𝓝[s] a := nhdsWithin_mono _ sdiff_subset
  have hSlope : Tendsto (fun b => (slope z a b*k b-l b)/(den b)) (𝓝[s \ {a}] a)
      (𝓝 ((z'*K-L)/(1-(t : ℂ)*K))) := by
    have hl := (((hasDerivWithinAt_iff_tendsto_slope.mp hZ).mul (hKC.mono_left hLe)).sub
      (hLC.mono_left hLe)).div (hDC.mono_left hLe) hD
    have hl' : Tendsto (fun b => (slope z a b*k b-l b)/(den b)) (𝓝[s \ {a}] a)
        (𝓝 ((z'*k a-l a)/(den a))) :=
      hl.congr' (Eventually.of_forall fun _ => rfl)
    simpa only [den,hK,hL] using hl'
  have hNear : ∀ᶠ b in 𝓝[s \ {a}] a, 0 < (w b).im :=
    ((Complex.continuous_im.continuousAt.comp_continuousWithinAt hW).eventually
      (lt_mem_nhds hPos)).filter_mono hLe
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply hSlope.congr'
  filter_upwards [hNear,self_mem_nhdsWithin (s := s \ {a}) (a := a),
    (hDC.eventually (IsOpen.mem_nhds isOpen_ne hD)).filter_mono hLe] with b hb hba hDb
  have hne : b ≠ a := hba.2
  have hbc : ((b-a : ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hSt := spectralMeasureStieltjes_map_affine_sub μ hBase hSpeed hBound b a hb hPos
  change spectralMeasureStieltjes (μ.map (affineSpectralPosition base speed b)) (w b) -
    spectralMeasureStieltjes (μ.map (affineSpectralPosition base speed a)) (w a) =
      (w b-w a)*k b-((b-a : ℝ):ℂ)*l b at hSt
  rw [← hFixed b hba.1,← hFixed a ha] at hSt
  have hEq : (m b-m a)*den b = (z b-z a)*k b-((b-a : ℝ):ℂ)*l b := by
    unfold den w at *
    linear_combination hSt
  symm
  apply (eq_div_iff hDb).mpr
  simp only [slope_def_module,RCLike.real_smul_eq_coe_mul,RCLike.ofReal_inv]
  rw [mul_assoc,hEq,mul_sub,← mul_assoc]
  congr 1
  change (((b-a : ℝ):ℂ)⁻¹)*(((b-a : ℝ):ℂ)*l b) = l b
  rw [← mul_assoc,inv_mul_cancel₀ hbc,one_mul]

end LevyProbe
