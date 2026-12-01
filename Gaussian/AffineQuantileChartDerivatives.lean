module

public import Gaussian.AffineLabelDerivativeBounds

/-! Exact center matching for the real affine interpolation of two quantile charts. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- The two starting quantile paths may use different finite center
offsets. Matching their values and densities fixes the common affine
value and reciprocal-density derivative at the chosen central label. -/
theorem affineClassicalSpectralLabel_center_matched
    {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) (hMonoF : Monotone F)
    (hMonoG : Monotone G) {N p q a x E ρ l₁ h₁ l₂ h₂ : ℝ}
    (hStrictF : StrictMonoOn F (Ioo l₁ h₁)) (hStrictG : StrictMonoOn G (Ioo l₂ h₂))
    (hE₁ : E ∈ Ioo l₁ h₁) (hE₂ : E ∈ Ioo l₂ h₂)
    (hρ : 0 < ρ) (hRF : F E = (x+p)/N) (hRG : G E = (x+q)/N)
    (hDF : HasDerivAt F ρ E) (hDG : HasDerivAt G ρ E) :
    let f := classicalSpectralLabel F N p
    let g := classicalSpectralLabel G N q
    let ψ := affineSpectralPosition f (fun u => g u-f u) a
    ψ x = E ∧ HasDerivAt ψ (N*ρ)⁻¹ x := by
  intro f g ψ
  have hf : f x = E := by
    change classicalSpectralLocation F ((x+p)/N) = E
    rw [← hRF]
    exact classicalSpectralLocation_cdf_of_strictMonoOn hMonoF hStrictF hE₁
  have hg : g x = E := by
    change classicalSpectralLocation G ((x+q)/N) = E
    rw [← hRG]
    exact classicalSpectralLocation_cdf_of_strictMonoOn hMonoG hStrictG hE₂
  have hD₁ : HasDerivAt f (N*ρ)⁻¹ x :=
    hasDerivAt_classicalSpectralLocation_label hF hMonoF hStrictF hE₁ hρ.ne' hDF hRF
  have hD₂ : HasDerivAt g (N*ρ)⁻¹ x :=
    hasDerivAt_classicalSpectralLocation_label hG hMonoG hStrictG hE₂ hρ.ne' hDG hRG
  refine ⟨?_,?_⟩
  · change f x+a*(g x-f x) = E
    rw [hf,hg,sub_self,mul_zero,add_zero]
  · have hD := hasDerivAt_affineSpectralPosition_of_hasDerivAt (a := a) hD₁ hD₂
    convert hD using 1
    ring

end LevyProbe
