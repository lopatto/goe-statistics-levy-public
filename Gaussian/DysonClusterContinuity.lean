module

public import Gaussian.DysonClusterRadiusStep
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Topology.Instances.Real.Lemmas

/-! Continuity of the centered radius and bilinear cluster displacement. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

theorem continuous_dysonClusterCenter : Continuous (dysonClusterCenter (ι := ι)) := by
  unfold dysonClusterCenter
  simp only [div_eq_mul_inv]
  exact (continuous_finsetSum _ fun i _ => continuous_apply i).mul continuous_const

theorem continuous_dysonClusterRadiusSq : Continuous (dysonClusterRadiusSq (ι := ι)) := by
  unfold dysonClusterRadiusSq
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_dysonClusterCenter).pow 2

theorem continuous_dysonClusterCenteredDot :
    Continuous (fun p : (ι → ℝ) × (ι → ℝ) => dysonClusterCenteredDot p.1 p.2) := by
  unfold dysonClusterCenteredDot
  exact continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).sub continuous_dysonClusterCenter).comp continuous_fst).mul
      ((continuous_apply i).comp continuous_snd)

end LevyProbe
