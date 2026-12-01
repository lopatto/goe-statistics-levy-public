module

public import Gaussian.ShortRangeComparisonCauchyObservables
public import Gaussian.TruncatedCauchyTimeTail
import Mathlib.Tactic.Linarith

/-! Actual continuum time derivative bounds from the paired cutoff generator. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- The time derivative of the actual comparison profile is controlled
by the Hessian only within one cutoff jump of the evaluation point. -/
theorem abs_shortRangeKernelCauchyComparisonProfile_timeDeriv_le
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (left right radius : ℕ) (scale amplitude : ℝ) (source : Fin n) (origin mesh : ℝ)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ s₁ t M : ℝ} (h₀ : 0 < s₀) (ht : s₁ ≤ t) (ω : Ω) (x : ℝ) :
    let f := shortRangeKernelCauchyComparisonProfile path left right radius scale amplitude source origin mesh
      density cutoff s₀ s₁
    (∀ y ∈ Icc (x - (cutoff : ℝ)) (x + (cutoff : ℝ)), |f.hess t ω y| ≤ M) →
    |f.timeDeriv t ω x| ≤ 2 * (density : ℝ) * (cutoff : ℝ) * M := by
  intro f hHess
  let τ := Real.toNNReal (t - s₁ + s₀)
  let w := shortRangeComparisonKernelWeight path left right radius scale amplitude source s₁ ω
  let F := f.value t ω
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (by linarith only [ht,h₀])
  have hAge : s₀ ≤ t - s₁ + s₀ := le_add_of_nonneg_left (sub_nonneg.mpr ht)
  have hValue : F = truncatedCauchyGridSmoothing τ density cutoff origin mesh w := by
    funext y
    exact shortRangeKernelCauchyComparisonProfile_spatialPartial_eq path left right radius scale amplitude source
      origin mesh hDensity hCutoff h₀ ht ω 0 y
  have hH (y : ℝ) : f.hess t ω y = iteratedDeriv 2 F y := by
    rw [hValue]
    exact shortRangeKernelCauchyComparisonProfile_spatialPartial_eq path left right radius scale amplitude source
      origin mesh hDensity hCutoff h₀ ht ω 2 y
  have hSmooth : ContDiff ℝ 2 F := by
    rw [hValue]
    exact (contDiff_truncatedCauchyFiniteSmoothing Finset.univ (flatParticleGrid origin mesh)
      (fun j => mesh * w j) hτ hDensity hCutoff).of_le (by simp)
  have hTime : f.timeDeriv t ω x = truncatedCauchySymmetricGenerator density cutoff F x :=
    truncatedCauchyComparisonProfile_timeDeriv_eq_generator Finset.univ (flatParticleGrid origin mesh)
      (fun ψ j => mesh * shortRangeComparisonKernelWeight path left right radius scale amplitude source s₁ ψ j)
      hDensity hCutoff h₀ hAge ω x
  rw [hTime]
  exact abs_truncatedCauchySymmetricGenerator_le_of_local_second_deriv hSmooth density cutoff
    (fun y hy => hH y ▸ hHess y hy)

end LevyProbe
