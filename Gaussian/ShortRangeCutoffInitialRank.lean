module

public import Gaussian.ShortRangeCutoffRankGeometry
public import Gaussian.ShortRangeDirectedCutoff

/-! Initial weights for an interior anchor and for an exterior inward crossing. -/

@[expose] public section

namespace LevyProbe

/-- For an interior source, its own rigidity controls the initial cutoff value.
For an exterior source, an inner witness places it on the less heavily weighted side. -/
theorem shortRange_cutoff_initial_le_of_rank {n : ℕ}
    (x reference : Fin n → ℝ) (hx : Monotone x) (hRef : Monotone reference)
    (source anchor witness : Fin n) {N C E offset : ℝ}
    (hN : 0 < N) (hC : 0 < C)
    (hCenter : |reference anchor| ≤ offset) (hAnchor : |x anchor-reference anchor| ≤ E)
    (hRig : |x witness-reference witness| ≤ E)
    (hSpacing : (Nat.dist witness.val anchor.val:ℝ) ≤ N*C*|reference witness-reference anchor|)
    (hWidth : N*C*(E+offset) ≤ (Nat.dist witness.val anchor.val:ℝ))
    (reverse : Bool) {ψ : ℝ → ℝ} (hAbs : ∀ y, |ψ y| ≤ |y|)
    (hSide : ∀ y, (if reverse then y ≤ 0 else 0 ≤ y) → ψ y ≤ 0)
    (hSource : source = anchor ∨ (if reverse then witness ≤ anchor ∧ source ≤ witness
      else anchor ≤ witness ∧ witness ≤ source)) :
    ψ (x source) ≤ E+offset := by
  have hBudget : 0 ≤ E+offset := add_nonneg ((abs_nonneg _).trans hAnchor) ((abs_nonneg _).trans hCenter)
  rcases hSource with rfl | hSource
  · calc
      ψ (x source) ≤ |ψ (x source)| := le_abs_self _
      _ ≤ |x source| := hAbs _
      _ = |(x source-reference source)+reference source| := by congr 1; ring
      _ ≤ |x source-reference source|+|reference source| := abs_add_le _ _
      _ ≤ E+offset := add_le_add hAnchor hCenter
  · apply (hSide _ ?_).trans hBudget
    cases reverse
    · change 0 ≤ x source
      have hW : N*C*(0+E+offset) ≤ (Nat.dist witness.val anchor.val:ℝ) := by simpa only [zero_add] using hWidth
      exact shortRange_right_cutoff_margin_of_rank_spacing x reference hx hRef hSource.1 hSource.2
        hN hC hCenter hRig hSpacing hW
    · change x source ≤ 0
      have hW : N*C*(0+E+offset) ≤ (Nat.dist witness.val anchor.val:ℝ) := by simpa only [zero_add] using hWidth
      simpa only [neg_zero] using shortRange_left_cutoff_margin_of_rank_spacing x reference hx hRef hSource.1
        hSource.2 hN hC hCenter hRig hSpacing hW

end LevyProbe
