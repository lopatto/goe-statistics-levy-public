module

public import Gaussian.TruncatedCauchyGridProfile
public import Gaussian.ShortRangeIndexSobolev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A physical margin from the finite sampled grid endpoints. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The initial source window stays a fixed physical distance from
both endpoints of the finite flat grid. The origin is arbitrary. -/
theorem shortRange_flat_grid_physical_endpoint_margin
    {n radius rankMargin : ℕ} (source : Fin n)
    (hLeft : rankMargin+radius ≤ source.val) (hRight : source.val+radius+rankMargin ≤ n)
    {origin mesh R : ℝ} (hMesh : 0 ≤ mesh) (hR : R < mesh*(rankMargin:ℝ))
    (j : Fin n) (hj : j ∈ shortRangeIndexBlock source radius) :
    R < flatParticleGrid origin mesh j-origin ∧
      R < origin+(n:ℝ)*mesh-flatParticleGrid origin mesh j := by
  have hDist : Nat.dist j.val source.val ≤ radius := by
    rw [Nat.dist_comm]
    exact (Finset.mem_filter.mp hj).2
  have hL : rankMargin ≤ j.val := by unfold Nat.dist at hDist; omega
  have hU : j.val+rankMargin ≤ n := by unfold Nat.dist at hDist; omega
  have hL' : (rankMargin:ℝ) ≤ (j.val:ℝ) := by exact_mod_cast hL
  have hU' : (j.val:ℝ)+(rankMargin:ℝ) ≤ (n:ℝ) := by exact_mod_cast hU
  constructor
  · refine hR.trans_le ((mul_le_mul_of_nonneg_left hL' hMesh).trans_eq ?_)
    unfold flatParticleGrid
    ring
  · refine hR.trans_le ((mul_le_mul_of_nonneg_left (show (rankMargin:ℝ) ≤ (n:ℝ)-(j.val:ℝ) by
      linarith only [hU']) hMesh).trans_eq ?_)
    unfold flatParticleGrid
    ring

end LevyProbe
