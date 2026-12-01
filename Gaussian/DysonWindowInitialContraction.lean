module

public import Gaussian.DysonCouplingProduct
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Same-signal contraction controls the continuous-path norm as the interpolation label varies. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- Any collection of collision-free paths from the same driving signal depends Lipschitz
continuously on the interpolation label, in the sup norm of the entire compact-time path. -/
theorem lipschitzWith_dysonWindowPath_of_interpolate {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {D : Set (Icc (0:ℝ) 1)} {x y : Fin n → ℝ} {C : DysonWindowPath n T}
    {Z : D → DysonWindowPath n T}
    (hG : ∀ α, ((dysonInterpolateInitial α.val.val x y,C),Z α) ∈ dysonWindowSolutionGraph n hT) :
    LipschitzWith ⟨Real.sqrt (∑ i, (x i-y i)^2),Real.sqrt_nonneg _⟩ Z := by
  let A := ∑ i, (x i-y i)^2
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine LipschitzWith.of_dist_le_mul fun α β => ?_
  change dist (Z α) (Z β) ≤ Real.sqrt A * dist α β
  rw [dist_eq_norm]
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖Z α t - Z β t‖ ≤ Real.sqrt A * dist α β
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  let X := extendDysonWindowPath hT (Z α)
  let Y := extendDysonWindowPath hT (Z β)
  have hX : X 0 = dysonInterpolateInitial α.val.val x y ∧
      DysonPathOn T (extendDysonWindowPath hT C) X := hG α
  have hY : Y 0 = dysonInterpolateInitial β.val.val x y ∧
      DysonPathOn T (extendDysonWindowPath hT C) Y := hG β
  have hEnergy := (hX.2.antitoneOn_difference_energy hY.2)
    (left_mem_Icc.2 hT) t.property t.property.1
  change (∑ j, (X t.val j - Y t.val j)^2) ≤ ∑ j, (X 0 j-Y 0 j)^2 at hEnergy
  have hCoord : (X t.val i-Y t.val i)^2 ≤ ∑ j, (X t.val j-Y t.val j)^2 :=
    Finset.single_le_sum (f:=fun j => (X t.val j-Y t.val j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hStart : (∑ j, (X 0 j-Y 0 j)^2) = (α.val.val-β.val.val)^2 * A := by
    rw [hX.1,hY.1,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((α.val.val*x j+(1-α.val.val)*y j) -
      (β.val.val*x j+(1-β.val.val)*y j))^2 = _
    ring
  have hB := hCoord.trans hEnergy
  rw [hStart] at hB
  have hXX : X t.val = Z α t := extendDysonWindowPath_of_mem hT _ t.property
  have hYY : Y t.val = Z β t := extendDysonWindowPath_of_mem hT _ t.property
  change |Z α t i-Z β t i| ≤ Real.sqrt A * |α.val.val-β.val.val|
  rw [hXX,hYY] at hB
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))).1
  rwa [mul_pow, Real.sq_sqrt hA, sq_abs, sq_abs, mul_comm A]

end LevyProbe
