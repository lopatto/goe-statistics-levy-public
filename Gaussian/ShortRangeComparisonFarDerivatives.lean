module

public import Gaussian.ShortRangeComparisonUniformFarTail
public import Gaussian.ShortRangeComparisonNearTaylor
import Mathlib.Tactic.Linarith

/-! Exterior derivative bounds for the sampled comparison profile and its small edges. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators NNReal

namespace LevyProbe

universe u

/-- The cutoff comparison profile and its spatial derivatives are polynomially
small at any spatial point separated from the source labels. The bound is
uniform in the density, particle count, and selected starting kernel. -/
theorem exists_shortRangeKernelCauchyComparisonProfile_far_spatialPartial_uniform
    {ε W D₁ D₂ : ℝ} (hε : 0 < ε) (hW : 0 ≤ W) (k : ℕ) :
    ∃ K > 0, ∀ {Ω : Type u} {n : ℕ} {start last : ℝ}
      (path : Ω → ShortRangeParticlePath n start last)
      (left right radius : ℕ) {rateScale amplitude : ℝ} (_hRate : 0 ≤ rateScale) (_hAmplitude : 0 ≤ amplitude)
      (source : Fin n) (origin : ℝ) {mesh : ℝ} (_hMesh : 0 ≤ mesh) (_hMass : mesh * amplitude ≤ W)
      {density cutoff : ℝ≥0} (_hDensity : 0 < density) (_hCutoff : 0 < cutoff) (_hCutoff₁ : cutoff ≤ 1)
      {N s₀ s₁ t : ℝ} (_hN : 1 ≤ N) (_h₀ : 0 < s₀) (_h₁ : s₁ ∈ Icc start last) (_ht : s₁ ≤ t)
      (ω : Ω) (nearby : Finset (Fin n)) (x : ℝ),
      N^(-D₁) ≤ ((density * Real.toNNReal (t - s₁ + s₀) : ℝ≥0) : ℝ) →
      density * Real.toNNReal (t - s₁ + s₀) ≤ cutoff →
      mesh * (∑ j ∈ Finset.univ \ nearby,
        shortRangeComparisonKernelWeight path left right radius rateScale amplitude source s₁ ω j) ≤
          N^(-(D₂ + D₁ * ((k + 1 : ℕ) : ℝ))) →
      (∀ j ∈ nearby, N^ε * (cutoff : ℝ) ≤ |x - flatParticleGrid origin mesh j|) →
      |truncatedCauchyComparisonMixedPartial Finset.univ (flatParticleGrid origin mesh)
        (fun p j => mesh * shortRangeComparisonKernelWeight path left right radius rateScale amplitude source s₁ p j)
        density cutoff s₀ s₀ s₁ 0 k t ω x| ≤ K * N^(-D₂) := by
  obtain ⟨K, hK, hTail⟩ := exists_abs_iteratedDeriv_truncatedCauchyGridSmoothing_le_far_density_clock hε hW D₁ D₂ k
  refine ⟨K, hK, ?_⟩
  intro Ω n start last path left right radius rateScale amplitude hRate hAmplitude source origin mesh hMesh hMass
    density cutoff hDensity hCutoff hCutoff₁ N s₀ s₁ t hN h₀ h₁ ht ω nearby x hEarly hDuration hOutside hSep
  let w := shortRangeComparisonKernelWeight path left right radius rateScale amplitude source s₁ ω
  have hWeight := shortRangeComparisonKernelWeight_nonneg_sum path left right radius hRate hAmplitude source h₁ ω
  have hWmass : mesh * (∑ j, w j) ≤ W := by
    rw [show (∑ j, w j) = amplitude from hWeight.2]
    exact hMass
  rw [shortRangeKernelCauchyComparisonProfile_spatialPartial_eq path left right radius rateScale amplitude source
    origin mesh hDensity hCutoff h₀ ht ω k x]
  exact hTail nearby w origin mesh N (Real.toNNReal (t - s₁ + s₀)) density cutoff x hN hEarly hDuration hCutoff₁
    hMesh hWeight.1 hWmass hOutside hSep

/-- A uniform far Hessian bound on an entire near-edge segment controls
both Taylor errors, including on the exterior cliques. -/
theorem shortRangeKernelCauchyComparisonProfile_nearTaylor_of_segment
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    {left right small large : ℕ} (scale amplitude : ℝ)
    (source : Fin n) (origin mesh : ℝ) {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ s₁ t C : ℝ} (h₀ : 0 < s₀) (hC : 0 ≤ C) (ω : Ω) (z : Fin n → ℝ) {i j : Fin n}
    (hGap : shortRangeIndexInverseGap left right small z i j ≠ 0) :
    let f := shortRangeKernelCauchyComparisonProfile path left right large scale amplitude source origin mesh
      density cutoff s₀ s₁
    (∀ u ∈ uIcc (z i) (z j), |f.hess t ω u| ≤ C) →
      |(f.grad t ω (z i) - f.grad t ω (z j)) * shortRangeIndexInverseGap left right small z i j| ≤ C ∧
      |f.value t ω (z j) - f.value t ω (z i) + f.grad t ω (z i) * (z i - z j)| ≤ C * (z i - z j)^2 := by
  intro f hH
  let weights (ψ : Ω) (k : Fin n) :=
    mesh * shortRangeComparisonKernelWeight path left right large scale amplitude source s₁ ψ k
  have hf (u : ℝ) : HasDerivAt (f.value t ω) (f.grad t ω u) u :=
    hasDerivAt_space_truncatedCauchyComparisonMixedPartial Finset.univ (flatParticleGrid origin mesh) weights
      hDensity hCutoff h₀ 0 0 t ω u
  have hg (u : ℝ) : HasDerivAt (f.grad t ω) (f.hess t ω u) u :=
    hasDerivAt_space_truncatedCauchyComparisonMixedPartial Finset.univ (flatParticleGrid origin mesh) weights
      hDensity hCutoff h₀ 0 1 t ω u
  exact shortRangeIndexInverseGap_nearTaylor_bounds hGap hC (fun u _ => hf u) (fun u _ => hg u) hH

end LevyProbe
