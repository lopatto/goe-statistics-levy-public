module

public import Gaussian.CanonicalMixedInnerAnchors

/-! The exact mixed bulk quantiles at finitely specified cumulative ranks. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- An actual classical position of the mixed probability law, including
its starting energy, exact cumulative rank and closed-time velocity. -/
structure CanonicalMixedInnerAnchorData (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (E R T rank initial : ℝ) : Prop where
  start : classicalSpectralLocation (fun e => (freeSpectralMeasureLaw μ 0).real (Iic e)) rank = initial
  rankIdentity :
    let F := fun t e => (freeSpectralMeasureLaw μ t).real (Iic e)
    let γ := fun t => classicalSpectralLocation (F t) rank
    ∀ t ∈ Icc 0 T, γ t ∈ Icc (E-R) (E+R) ∧ F t (γ t) = rank
  velocity :
    let F := fun t e => (freeSpectralMeasureLaw μ t).real (Iic e)
    let γ := fun t => classicalSpectralLocation (F t) rank
    let m := fun t e => freeSpectralMeasureStieltjes μ t (e:ℂ)
    ContinuousOn γ (Icc 0 T) ∧
    ∃ rate : ℝ → ℝ, ContinuousOn rate (Icc 0 T) ∧
      (∀ t ∈ Ioc 0 T, rate t = (m t (γ t)).re) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (-(rate t)) (Icc 0 T) t

/-- An admissible inner starting energy determines the actual rank path
with its true finite-label normalization. -/
theorem canonicalMixedInnerAnchorData_of_initial_rank
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {E R T t₀ c D b V P ρ₀ initial rank : ℝ}
    (hT : 0 ≤ T) (hR : 0 < R) (ht₀ : 0 < t₀) (hc : 0 < c) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hData : CanonicalMixedBulkWindow μ E R T t₀ c D b V P ρ₀)
    (hInitial : |initial-E| ≤ R/4) (hSmall : 2*D*Real.sqrt T < c*(R/2))
    (hAtom : μ {initial} = 0) (hRank : μ.real (Iic initial) = rank) :
    CanonicalMixedInnerAnchorData μ E R T rank initial := by
  obtain ⟨hZero,hAt,v,hv,hvr,_,hγ,hDer⟩ := canonicalMixedBulkWindow_inner_anchor μ hT hR ht₀ hc hD hP
    hData hInitial hSmall hAtom
  refine ⟨by simpa only [hRank] using hZero,?_,?_⟩
  · dsimp only
    intro t ht
    obtain ⟨htMem,htRank,_⟩ := hAt t ht
    exact ⟨by simpa only [hRank] using htMem,by simpa only [hRank] using htRank⟩
  · exact ⟨by simpa only [hRank] using hγ,v,hv,
      by simpa only [hRank] using hvr,by simpa only [hRank] using hDer⟩

end LevyProbe
