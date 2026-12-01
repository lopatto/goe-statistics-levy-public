module

public import Gaussian.ShortRangeComparisonCauchyCurvature
public import Gaussian.ShortRangeComparisonNearTaylor
public import Gaussian.ShortRangeComparisonSegmentGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The near-edge Taylor estimates for the actual cutoff comparison profiles. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- The actual cutoff comparison uses the local Cauchy Hessian envelope
in both near terms, with no reciprocal-gap loss. -/
theorem shortRangeKernelCauchyComparisonProfile_nearTaylor_of_bulk
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    {left right small large : ℕ} {scale amplitude : ℝ} (hScale : 0 ≤ scale) (hAmp : 0 ≤ amplitude)
    (source : Fin n) (origin : ℝ) {mesh : ℝ} (hMesh : 0 ≤ mesh)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ s₁ t δ : ℝ} (h₀ : 0 < s₀) (hs₁ : s₁ ∈ Icc start last) (ht : s₁ ≤ t)
    (hNear : (small:ℝ)*mesh+2*δ ≤ Real.pi*(density:ℝ)*(t-s₁+s₀))
    (ω : Ω) (z : Fin n → ℝ) {i j : Fin n} (hi : i.val ∈ Icc left right)
    (hGap : shortRangeIndexInverseGap left right small z i j ≠ 0)
    (hRigid : ∀ k : Fin n, Nat.dist i.val k.val ≤ small → |z k-flatParticleGrid origin mesh k| ≤ δ) :
    let f := shortRangeKernelCauchyComparisonProfile path left right large scale amplitude source origin mesh
      density cutoff s₀ s₁
    let w := shortRangeComparisonKernelWeight path left right large scale amplitude source s₁ ω
    let C := shortRangeComparisonCauchyCurvature (Real.toNNReal (t-s₁+s₀)) density cutoff origin mesh w (z i)
    0 ≤ C ∧
      |(f.grad t ω (z i)-f.grad t ω (z j))*shortRangeIndexInverseGap left right small z i j| ≤ C ∧
      |f.value t ω (z j)-f.value t ω (z i)+f.grad t ω (z i)*(z i-z j)| ≤ C*(z i-z j)^2 := by
  intro f w C
  let age := t-s₁+s₀
  let τ := Real.toNNReal age
  let weights (ψ : Ω) (k : Fin n) := mesh*shortRangeComparisonKernelWeight path left right large scale amplitude source s₁ ψ k
  have hAge : 0 < age := by dsimp only [age]; linarith only [ht,h₀]
  have hτ : 0 < τ := Real.toNNReal_pos.mpr hAge
  have hElapsed : (τ:ℝ) = age := Real.coe_toNNReal _ hAge.le
  have hW := (shortRangeComparisonKernelWeight_nonneg_sum path left right large hScale hAmp source hs₁ ω).1
  have hγ : 0 < Real.toNNReal (Real.pi*(density:ℝ)*(τ:ℝ)) := Real.toNNReal_pos.mpr (by positivity)
  have hC : 0 ≤ C := by
    unfold C shortRangeComparisonCauchyCurvature
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
    exact mul_nonneg (mul_nonneg hMesh (hW k)) ((cauchyPDF_pos 0 hγ.ne' _).le)
  have hMask : shortRangeIndexAdjacent left right small i j := by
    by_contra h
    exact hGap (by simp only [shortRangeIndexInverseGap,ite_eq_right h])
  have hDist : Nat.dist i.val j.val ≤ small :=
    ((mem_shortRangeIndexNeighbors_of_bulk hi j).mp ((mem_shortRangeIndexNeighbors _ _ _ _ _).mpr hMask)).2
  have hH (u : ℝ) (hu : u ∈ uIcc (z i) (z j)) : |f.hess t ω u| ≤ C := by
    have hR := abs_sub_le_of_shortRangeIndexNearSegment_bulk hi hMask z origin hMesh (hRigid i (by simp)) (hRigid j hDist) hu
    have hNear' : |u-z i| ≤ Real.pi*(density:ℝ)*(τ:ℝ) := by rw [hElapsed]; exact hR.trans hNear
    have h := abs_iteratedDeriv_two_truncatedCauchyGridSmoothing_le_curvature hτ hDensity hCutoff origin hMesh w hW hNear'
    have hF : f.hess t ω u = iteratedDeriv 2 (truncatedCauchyGridSmoothing τ density cutoff origin mesh w) u :=
      shortRangeKernelCauchyComparisonProfile_spatialPartial_eq path left right large scale amplitude source origin mesh
        hDensity hCutoff h₀ ht ω 2 u
    rw [hF]
    exact h
  have hf (u : ℝ) : HasDerivAt (f.value t ω) (f.grad t ω u) u :=
    hasDerivAt_space_truncatedCauchyComparisonMixedPartial Finset.univ (flatParticleGrid origin mesh) weights
      hDensity hCutoff h₀ 0 0 t ω u
  have hg (u : ℝ) : HasDerivAt (f.grad t ω) (f.hess t ω u) u :=
    hasDerivAt_space_truncatedCauchyComparisonMixedPartial Finset.univ (flatParticleGrid origin mesh) weights
      hDensity hCutoff h₀ 0 1 t ω u
  exact ⟨hC,shortRangeIndexInverseGap_nearTaylor_bounds hGap hC (fun u _ => hf u) (fun u _ => hg u) hH⟩

end LevyProbe
