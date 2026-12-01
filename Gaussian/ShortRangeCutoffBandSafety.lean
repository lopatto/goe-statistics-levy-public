module

public import Gaussian.ShortRangeCutoffSafetyGeometry
public import Gaussian.ShortRangeCutoffRankGeometry

/-! A classical band and rank witnesses imply the actual cutoff stopping inequalities. -/

@[expose] public section

open Set

namespace LevyProbe

/-- The two guard ranks stay on the specified plateaus. A third rank inside
the same rigidity band witnesses the distant target, which may itself lie outside
the band. The same construction works for either crossing direction. -/
theorem shortRangeCutoffSafe_of_rank_witnesses {n : ℕ} {outerLeft outerRight : ℕ}
    (anchor l r source target witness : Fin n) (ψ : ℝ → ℝ)
    (initial x reference F : Fin n → ℝ) (θ : ℝ)
    (hx : Monotone x) (hRef : Monotone reference)
    (hl : l ≤ anchor) (hr : anchor ≤ r)
    {plateau margin N C S E H ν L p distance offset : ℝ} (hN : 0 < N) (hC : 0 < C)
    (hCenter : |reference anchor| ≤ offset)
    (hAnchor : anchor.val ∈ Icc outerLeft outerRight)
    (hLeft : l.val ∈ Icc outerLeft outerRight) (hRight : r.val ∈ Icc outerLeft outerRight)
    (hWitness : witness.val ∈ Icc outerLeft outerRight)
    (hRig : ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |x i-reference i| ≤ E)
    (hUpper : ∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
      |reference i-reference j| ≤ S*(Nat.dist i.val j.val:ℝ))
    (hLower : ∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
      (Nat.dist i.val j.val:ℝ) ≤ N*C*|reference i-reference j|)
    (hPositionL : N*C*(plateau+margin+E+offset) ≤ (Nat.dist l.val anchor.val:ℝ))
    (hPositionR : N*C*(plateau+margin+E+offset) ≤ (Nat.dist r.val anchor.val:ℝ))
    (hPositionTarget : N*C*(distance+E+offset) ≤ (Nat.dist witness.val anchor.val:ℝ))
    (hWeight : (witness ≤ anchor ∧ target ≤ witness ∧ ∀ y ≤ -distance, p ≤ ν*ψ y) ∨
      (anchor ≤ witness ∧ witness ≤ target ∧ ∀ y ≥ distance, p ≤ ν*ψ y))
    (hForce : ∀ i : Fin n, l < i → i < r → |F i-θ| ≤ H) (hInitial : ψ (initial source) ≤ L) :
    shortRangeCutoffSafe outerLeft outerRight l r source target ψ (-plateau) plateau margin N C S E H ν L p
      initial x reference F θ := by
  have hML := shortRange_left_cutoff_margin_of_rank_spacing x reference hx hRef hl le_rfl
    hN hC hCenter (hRig l hLeft) (hLower l anchor hLeft hAnchor) hPositionL
  have hMR := shortRange_right_cutoff_margin_of_rank_spacing x reference hx hRef hr le_rfl
    hN hC hCenter (hRig r hRight) (hLower r anchor hRight hAnchor) hPositionR
  refine ⟨hx,by linarith only [hML],hMR,hRig,hUpper,hLower,hForce,hInitial,?_⟩
  rcases hWeight with ⟨hw,ht,hψ⟩ | ⟨hw,ht,hψ⟩
  · exact hψ _ (shortRange_left_cutoff_margin_of_rank_spacing x reference hx hRef hw ht
      hN hC hCenter (hRig witness hWitness) (hLower witness anchor hWitness hAnchor) hPositionTarget)
  · exact hψ _ (shortRange_right_cutoff_margin_of_rank_spacing x reference hx hRef hw ht
      hN hC hCenter (hRig witness hWitness) (hLower witness anchor hWitness hAnchor) hPositionTarget)

end LevyProbe
