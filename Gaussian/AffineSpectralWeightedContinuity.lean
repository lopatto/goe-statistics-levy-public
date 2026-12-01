module

public import Gaussian.AffineSpectralMeasure

/-! Joint continuity of the weighted pole moments on positive internal heights. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace LevyProbe

/-- The weighted pole moment is jointly continuous when both the affine label and the
internal spectral argument vary. This covers the first and second moments entering
the physical centering-rate derivative. -/
theorem continuousAt_affineSpectralKernel_weighted_pow_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    {q : X → ℂ} (hq : Measurable q) {Q : ℝ} (hQ : ∀ᵐ x ∂μ, ‖q x‖ ≤ Q)
    (k : ℕ) (a : ℝ) {w : ℂ} (hw : 0 < w.im) :
    ContinuousAt (fun p : ℝ × ℂ => ∫ x, q x*(affineSpectralKernel base speed p.1 p.2 x)^k ∂μ)
      (a,w) := by
  have hNear : ∀ᶠ p : ℝ × ℂ in 𝓝 (a,w), w.im/2 < p.2.im :=
    ((Complex.continuous_im.comp continuous_snd).continuousAt (x := (a,w))).eventually
      (lt_mem_nhds (half_lt_self hw))
  refine continuousAt_of_dominated (bound:=fun _ => Q*((w.im/2)⁻¹)^k) ?_ ?_
    (integrable_const _) ?_
  · exact hNear.mono fun p hp =>
      (hq.mul ((measurable_affineSpectralKernel hBase hSpeed p.1
        ((half_pos hw).trans hp)).pow_const k)).aestronglyMeasurable
  · apply hNear.mono
    intro p hp
    apply hQ.mono
    intro x hx
    have hKernel := (norm_affineSpectralKernel_le base speed p.1 ((half_pos hw).trans hp) x).trans
      (inv_anti₀ (half_pos hw) hp.le)
    rw [norm_mul,norm_pow]
    exact mul_le_mul hx (pow_le_pow_left₀ (norm_nonneg _) hKernel k)
      (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans hx)
  · apply ae_of_all
    intro x
    have hPole : Continuous (fun p : ℝ × ℂ => ((affineSpectralPosition base speed p.1 x : ℝ) : ℂ)) := by
      apply Complex.continuous_ofReal.comp
      unfold affineSpectralPosition
      exact continuous_const.add (continuous_fst.mul continuous_const)
    have hf : ContinuousAt (fun p : ℝ × ℂ => affineSpectralKernel base speed p.1 p.2 x) (a,w) := by
      unfold affineSpectralKernel spectralCauchyKernel
      exact (hPole.sub continuous_snd).continuousAt.inv₀ (pole_sub_ne_zero_of_im_pos hw _)
    exact continuousAt_const.mul (hf.pow k)

/-- A continuously varying affine label and positive internal argument give continuous
weighted pole moments along the entire parameter carrier. -/
theorem continuous_affineSpectralKernel_weighted_pow_integral
    {X P : Type*} [MeasurableSpace X] [TopologicalSpace P]
    (μ : Measure X) [IsFiniteMeasure μ]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    {q : X → ℂ} (hq : Measurable q) {Q : ℝ} (hQ : ∀ᵐ x ∂μ, ‖q x‖ ≤ Q)
    (k : ℕ) {a : P → ℝ} {w : P → ℂ} (ha : Continuous a) (hw : Continuous w)
    (hPos : ∀ p, 0 < (w p).im) :
    Continuous (fun p => ∫ x, q x*(affineSpectralKernel base speed (a p) (w p) x)^k ∂μ) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  let pair (b : P) := (a b,w b)
  have hPair : ContinuousAt pair p := (ha.prodMk hw).continuousAt
  have h := continuousAt_affineSpectralKernel_weighted_pow_integral μ hBase hSpeed hq hQ k (a p) (hPos p)
  exact ContinuousAt.comp (f:=pair) (x:=p) h hPair

end LevyProbe
