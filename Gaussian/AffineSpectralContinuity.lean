module

public import Gaussian.AffineSpectralMeasure

/-! Joint positive-height continuity for the Stieltjes transform of affine transports. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

theorem continuousAt_spectralMeasureStieltjes_map_affine {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {base speed : X → ℝ}
    (hBase : Measurable base) (hSpeed : Measurable speed) (a : ℝ) {w : ℂ} (hw : 0 < w.im) :
    ContinuousAt (fun p : ℝ × ℂ =>
      spectralMeasureStieltjes (μ.map (affineSpectralPosition base speed p.1)) p.2) (a,w) := by
  let G := fun (p : ℝ × ℂ) (x : X) => affineSpectralKernel base speed p.1 p.2 x
  have hNear : ∀ᶠ p : ℝ × ℂ in 𝓝 (a,w), w.im/2 < p.2.im :=
    ((Complex.continuous_im.comp continuous_snd).continuousAt (x := (a,w))).eventually
      (lt_mem_nhds (half_lt_self hw))
  have hI : ContinuousAt (fun p => ∫ x, G p x ∂μ) (a,w) := by
    refine continuousAt_of_dominated (bound := fun _ => (w.im/2)⁻¹) ?_ ?_
      (integrable_const _) ?_
    · exact hNear.mono fun p hp => (measurable_affineSpectralKernel hBase hSpeed p.1
        ((half_pos hw).trans hp)).aestronglyMeasurable
    · exact hNear.mono fun p hp => ae_of_all _ fun x =>
        (norm_affineSpectralKernel_le base speed p.1 ((half_pos hw).trans hp) x).trans
          (inv_anti₀ (half_pos hw) hp.le)
    · apply ae_of_all
      intro x
      have hP : Continuous (fun p : ℝ × ℂ => ((affineSpectralPosition base speed p.1 x : ℝ) : ℂ)) := by
        apply Complex.continuous_ofReal.comp
        unfold affineSpectralPosition
        exact continuous_const.add (continuous_fst.mul continuous_const)
      unfold G affineSpectralKernel spectralCauchyKernel
      exact (hP.sub continuous_snd).continuousAt.inv₀ (pole_sub_ne_zero_of_im_pos hw _)
  apply hI.congr
  exact hNear.mono fun p hp =>
    (spectralMeasureStieltjes_map_affine μ hBase hSpeed p.1 ((half_pos hw).trans hp)).symm

end LevyProbe
