module

public import Gaussian.ShortRangeOmittedGapCorridor
public import Gaussian.ShortRangeMaskedVariation

/-! The index cutoff connects the shortened equation with the parabolic and omitted-gap estimates. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

@[simp] theorem mem_shortRangeIndexNeighbors {n : ℕ} (left right radius : ℕ) (i j : Fin n) :
    j ∈ shortRangeIndexNeighbors left right radius i ↔ shortRangeIndexAdjacent left right radius i j := by
  simp [shortRangeIndexNeighbors]

theorem shortRangeIndexNeighbors_symmetric {n : ℕ} (left right radius : ℕ) (i j : Fin n) :
    j ∈ shortRangeIndexNeighbors left right radius i ↔ i ∈ shortRangeIndexNeighbors left right radius j := by
  simpa only [mem_shortRangeIndexNeighbors] using shortRangeIndexAdjacent_comm left right radius i j

/-- On a bulk row the same-side exterior blocks are absent, so the neighbor sum
is precisely the discrete distance cutoff used in the omitted-force estimate. -/
theorem mem_shortRangeIndexNeighbors_of_bulk {n left right radius : ℕ} {i : Fin n}
    (hi : i.val ∈ Icc left right) (j : Fin n) :
    j ∈ shortRangeIndexNeighbors left right radius i ↔ i ≠ j ∧ Nat.dist i.val j.val ≤ radius := by
  simp [shortRangeIndexAdjacent,not_lt_of_ge hi.1,not_lt_of_ge hi.2]

/-- The shortened trajectory's exact derivative has the cutoff parabolic rates. -/
theorem shortRangeMaskedComparisonRate_self_eq_indexRate {n : ℕ} (left right radius : ℕ)
    (N : ℝ) (z : Fin n → ℝ) :
    shortRangeMaskedComparisonRate (shortRangeIndexNeighbors left right radius) N z z =
      shortRangeIndexRate left right radius N⁻¹ z := by
  funext i j
  simp only [shortRangeMaskedComparisonRate,shortRangeIndexRate,mem_shortRangeIndexNeighbors,pow_two]

/-- Rigidity on the enlarged bulk implies the omitted-gap bound for the same
actual neighbor mask used in the shortened evolution and its label derivative. -/
theorem abs_particle_gap_ge_of_omitted_neighbors {n left right radius outerLeft outerRight : ℕ}
    {i j : Fin n} (hij : i ≠ j) (hMiddle : left ≤ right)
    (hLeft : outerLeft+radius ≤ left) (hRight : right+radius ≤ outerRight)
    (hOmit : j ∈ Finset.univ \ shortRangeIndexNeighbors left right radius i) (hRadius : 0 < radius)
    (z reference : Fin n → ℝ) (hOrder : StrictMono z) {mesh error : ℝ} (hMesh : 0 ≤ mesh)
    (hError : 4*error ≤ mesh*(radius:ℝ))
    (hRigid : ∀ k : Fin n, k.val ∈ Icc outerLeft outerRight → |z k-reference k| ≤ error)
    (hSpacing : ∀ k l : Fin n, k.val ∈ Icc outerLeft outerRight → l.val ∈ Icc outerLeft outerRight →
      mesh*(Nat.dist k.val l.val : ℝ) ≤ |reference k-reference l|) :
    mesh*(radius:ℝ)/2 ≤ |z i-z j| :=
  abs_particle_gap_ge_of_omitted_classical_corridor hij hMiddle hLeft hRight
    (fun h => (Finset.mem_sdiff.1 hOmit).2 ((mem_shortRangeIndexNeighbors _ _ _ _ _).2 h))
    hRadius z reference hOrder hMesh hError hRigid hSpacing

end LevyProbe
