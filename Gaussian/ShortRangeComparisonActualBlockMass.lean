module

public import Gaussian.ShortRangeComparisonCauchyObservables
public import Gaussian.ShortRangeProfileBlockComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Comparing the observed block masses of the actual selected kernel and profile.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- The path-selected amplitude is the scaled column of the very same
finite evolution used for the semigroup and cutoff estimates. -/
theorem shortRangeComparisonKernelWeight_eq_scaled_column
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (left right radius : ℕ) {scale : ℝ} (hScale : 0 ≤ scale) (amplitude : ℝ) (source : Fin n)
    {t : ℝ} (ht : t ∈ Icc start last) (ω : Ω) :
    let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right radius scale (path ω))
    shortRangeComparisonKernelWeight path left right radius scale amplitude source t ω =
      fun i => amplitude * U start t i source := by
  intro U
  funext i
  unfold shortRangeComparisonKernelWeight
  rw [shortRangeMeasurableParticleKernel_apply left right radius hScale (path ω) ⟨le_rfl,ht.1,ht.2⟩]

/-- `universalityperturbation2`: (3.170)–(3.171) for the actual
comparison profile, fixed auxiliary start, and selected masked kernel.
The two kernel tail inputs can use separate source and observation scales. -/
theorem shortRangeKernelCauchyComparisonPaths_abs_block_mass_le
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (position r : ℝ → Ω → Fin n → ℝ) (left right cutoffRadius : ℕ)
    {scale amplitude : ℝ} (hScale : 0 ≤ scale) (hAmp : 0 < amplitude) (hNormalize : scale = amplitude⁻¹)
    (center source : Fin n) {radius initialRadius margin : ℕ} (hInitial : 0 < initialRadius) (hMargin : 0 < margin)
    (hBuffer : Nat.dist center.val source.val + initialRadius + margin ≤ radius)
    (origin : ℝ) {mesh rigidity : ℝ} (hMesh : 0 < mesh) (hRigid₀ : 0 ≤ rigidity)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ s₁ t : ℝ} (h₀ : 0 < s₀) (hs₁ : s₁ ∈ Icc start last) (ht : t ∈ Icc s₁ last) (ω : Ω)
    (hDistinct : path ω ∈ shortRangeDistinctParticlePaths n start last)
    (hPosition : ∀ q : Icc start last, position q.val ω = path ω q)
    (hSmall : rigidity ≤ Real.pi * (density : ℝ) * (t - s₁ + s₀))
    (hRigid : ∀ i ∈ shortRangeIndexBlock center radius,
      |position t ω i - flatParticleGrid origin mesh i| ≤ rigidity)
    {R : ℝ} (hEndpoint : ∀ j ∈ shortRangeIndexBlock source initialRadius,
      R < flatParticleGrid origin mesh j - origin ∧
      R < origin + (n : ℝ) * mesh - flatParticleGrid origin mesh j)
    {startTail observeTail : ℝ} (hStartTail : 0 ≤ startTail) (hObserveTail : 0 ≤ observeTail) :
    let p := shortRangeKernelCauchyComparisonPaths path position r left right cutoffRadius scale amplitude source
      origin mesh density cutoff s₀ s₁
    let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right cutoffRadius scale (path ω))
    let age := t - s₁ + s₀
    let γ := Real.pi * (density : ℝ) * age
    let u := 2 * age * (density : ℝ) / (cutoff : ℝ)
    let block := shortRangeIndexBlock center radius
    (∀ i, initialRadius < Nat.dist source.val i.val →
      U start s₁ i source ≤ startTail * ((Nat.dist source.val i.val : ℝ)^2)⁻¹) →
    (∀ i, margin < Nat.dist source.val i.val →
      U start t i source ≤ observeTail * ((Nat.dist source.val i.val : ℝ)^2)⁻¹) →
    |scale * ((∑ i ∈ block, p.weight t ω i) - (∑ i ∈ block, p.value t ω i))| ≤
      observeTail * (2 / (margin : ℝ)) +
      ((9 * Real.exp (u * (Real.pi + 1)) * (rigidity / γ)) * (1 + mesh / γ) +
        (mesh * (3 * Real.exp (u * (Real.pi + 1)) / γ) +
          2 * Real.exp ((2 * age * (density : ℝ) - R) / (cutoff : ℝ))) +
        (2 * (density : ℝ) * age * Real.exp u / mesh) * (2 / (margin : ℝ))) +
      (1 + Real.exp u * (3 * (1 + mesh / γ))) * (startTail * (2 / (initialRadius : ℝ))) := by
  intro p U age γ u block hStartDecay hObserveDecay
  let τ := Real.toNNReal age
  have hAge : 0 < age := by dsimp only [age]; linarith only [ht.1,h₀]
  have hτ : 0 < τ := Real.toNNReal_pos.mpr hAge
  have hAgeEq : (τ : ℝ) = age := Real.coe_toNNReal _ hAge.le
  have hγ : 0 < γ := by unfold γ; positivity
  have hU : ShortRangeKernelOn (fun q => shortRangeIndexRate left right cutoffRadius scale (position q ω))
      start last U :=
    shortRangeParticleKernel_spec left right cutoffRadius scale hDistinct (fun q => position q ω) hPosition
  have hW (q : ℝ) (hq : q ∈ Icc start last) :
      p.weight q ω = fun i => amplitude * U start q i source :=
    shortRangeComparisonKernelWeight_eq_scaled_column path left right cutoffRadius hScale amplitude source hq ω
  have hF (i : Fin n) : p.value t ω i =
      truncatedCauchyGridSmoothing τ density cutoff origin mesh (p.weight s₁ ω) (position t ω i) := by
    have h := shortRangeKernelCauchyComparisonProfile_spatialPartial_eq path left right cutoffRadius scale amplitude
      source origin mesh hDensity hCutoff h₀ ht.1 ω 0 (position t ω i)
    simp only [iteratedDeriv_zero] at h
    exact h
  have hStart : start ∈ Icc start last := ⟨le_rfl,hs₁.1.trans hs₁.2⟩
  have ht' : t ∈ Icc start last := ⟨hs₁.1.trans ht.1,ht.2⟩
  have h := hU.abs_profile_blockComparison_le
    (fun q _ => shortRangeIndexRate_comm left right cutoffRadius scale (position q ω))
    (fun q _ => shortRangeIndexRate_nonneg left right cutoffRadius hScale (position q ω))
    hStart hs₁ ht' center source hInitial hMargin hBuffer hτ hDensity hCutoff origin hMesh hRigid₀ hAmp
    (hAgeEq ▸ hSmall) (position t ω) hRigid hEndpoint hStartTail hObserveTail hStartDecay hObserveDecay
  dsimp only at h
  rw [hAgeEq,Real.coe_toNNReal _ hγ.le] at h
  simp_rw [hF]
  rw [hNormalize,hW t ht',hW s₁ hs₁]
  exact h

end LevyProbe
