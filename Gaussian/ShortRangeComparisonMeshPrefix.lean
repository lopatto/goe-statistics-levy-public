module

public import Gaussian.ShortRangeComparisonPaths
public import Gaussian.ShortRangePathwiseRectangleGrid
public import Gaussian.ShortRangePredictableQuadratic

/-! The stochastic comparison energy is approximated by the linear mesh noise. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators NNReal

namespace LevyProbe
namespace ShortRangeComparisonPaths

variable {Ω ι : Type*} [Fintype ι] (p : ShortRangeComparisonPaths Ω ι)

/-- One common grid includes all prefixes. The drift and Taylor errors of a
prefix are bounded by the corresponding absolute errors on the entire grid. -/
theorem abs_remainder_sub_meshNoise_le
    {scale : ℝ} (hScale : 0 ≤ scale) (σ : ℝ) (nodes : ℕ → ℝ) (noise : ℕ → Ω → ι → ℝ)
    (variance : ℕ → ℝ≥0) (hVariance : ∀ j, (variance j:ℝ) = nodes (j+1)-nodes j)
    {m n : ℕ} (hmn : m ≤ n) (ω : Ω)
    (hInt : ∀ j < n, IntervalIntegrable (fun t => p.drift scale σ t ω) volume (nodes j) (nodes (j+1))) :
    |shortRangeComparisonEnergyRemainder scale (nodes 0) p.diff (p.drift scale σ) ω (nodes m)-
      shortRangeGaussianGridSum
        (fun j => shortRangeComparisonEnergyNoiseCoeff scale σ p.diff p.grad (nodes j)) noise m ω| ≤
    |∑ j ∈ Finset.range m, weightedCenteredSquare (fun _ => variance j)
      (p.quadraticCoeff scale σ (nodes j) ω) (noise j ω)| +
      scale*(∑ j ∈ Finset.range n, ∑ i, p.cellError σ (nodes j) (nodes (j+1)) (noise j ω i) ω i) +
      shortRangeRectangleError (fun t => p.drift scale σ t ω) nodes n := by
  have hStep := abs_shortRangeComparisonEnergyMeshRemainder_sub_linear_le hScale σ
    (∫ t in nodes 0..nodes m, p.drift scale σ t ω) m nodes
    (fun j i => p.weight (nodes j) ω i) (fun j i => p.value (nodes j) ω i)
    (fun j i => p.timeDeriv (nodes j) ω i) (fun j i => p.grad (nodes j) ω i)
    (fun j i => p.hess (nodes j) ω i) (fun j i => p.amplitudeDrift (nodes j) ω i)
    (fun j i => p.particleDrift (nodes j) ω i) (fun j i => noise j ω i)
  let term (j : ℕ) := ∑ i, p.cellError σ (nodes j) (nodes (j+1)) (noise j ω i) ω i
  have hTerm : (∑ j ∈ Finset.range m, term j) ≤ ∑ j ∈ Finset.range n, term j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun j _ _ =>
      Finset.sum_nonneg fun i _ => p.cellError_nonneg σ (nodes j) (nodes (j+1)) (noise j ω i) ω i
  have hRect := abs_shortRangeRectanglePrefix_le (fun t => p.drift scale σ t ω) nodes hmn hInt
  have hD : |(∑ j ∈ Finset.range m, p.drift scale σ (nodes j) ω*(nodes (j+1)-nodes j))-
      (∫ t in nodes 0..nodes m, p.drift scale σ t ω)| ≤
      shortRangeRectangleError (fun t => p.drift scale σ t ω) nodes n := hRect
  simp only [weightedCenteredSquare,quadraticCoeff,hVariance]
  exact hStep.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hTerm hScale)) hD)

end ShortRangeComparisonPaths
end LevyProbe
