module

public import Gaussian.ShortRangeRigidityCutoffGeometry
public import Gaussian.ShortRangeCutoffWeights

/-! Classical rank spacing supplies both cutoff margins and distant entry weights. -/

@[expose] public section

namespace LevyProbe

/-- A left witness within the available rigidity band gives the same spatial
separation for any farther-left target, even when that target lies outside the band.
The anchor may have a controlled displacement from the moving reference. -/
theorem shortRange_left_cutoff_margin_of_rank_spacing {n : ℕ}
    (x reference : Fin n → ℝ) (hx : Monotone x) (hRef : Monotone reference)
    {anchor witness target : Fin n} (hOrder : witness ≤ anchor) (hTarget : target ≤ witness)
    {N C D E M : ℝ} (hN : 0 < N) (hC : 0 < C)
    (hCenter : |reference anchor| ≤ M) (hRig : |x witness-reference witness| ≤ E)
    (hSpacing : (Nat.dist witness.val anchor.val:ℝ) ≤ N*C*|reference witness-reference anchor|)
    (hWidth : N*C*(D+E+M) ≤ (Nat.dist witness.val anchor.val:ℝ)) :
    x target ≤ -D := by
  have hSigned : |reference witness-reference anchor| = reference anchor-reference witness := by
    rw [abs_of_nonpos (sub_nonpos.mpr (hRef hOrder))]
    ring
  have hSep : D+E+M ≤ reference anchor-reference witness := by
    rw [hSigned] at hSpacing
    exact le_of_mul_le_mul_left (hWidth.trans hSpacing) (mul_pos hN hC)
  apply shortRange_cutoff_left_margin_of_rigidity x reference hx hTarget hRig
  linarith only [hSep,(abs_le.mp hCenter).2]

/-- The corresponding right witness bounds every farther-right particle. -/
theorem shortRange_right_cutoff_margin_of_rank_spacing {n : ℕ}
    (x reference : Fin n → ℝ) (hx : Monotone x) (hRef : Monotone reference)
    {anchor witness target : Fin n} (hOrder : anchor ≤ witness) (hTarget : witness ≤ target)
    {N C D E M : ℝ} (hN : 0 < N) (hC : 0 < C)
    (hCenter : |reference anchor| ≤ M) (hRig : |x witness-reference witness| ≤ E)
    (hSpacing : (Nat.dist witness.val anchor.val:ℝ) ≤ N*C*|reference witness-reference anchor|)
    (hWidth : N*C*(D+E+M) ≤ (Nat.dist witness.val anchor.val:ℝ)) :
    D ≤ x target := by
  have hSep : D+E+M ≤ reference witness-reference anchor := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hRef hOrder))] at hSpacing
    exact le_of_mul_le_mul_left (hWidth.trans hSpacing) (mul_pos hN hC)
  apply shortRange_cutoff_right_margin_of_rigidity x reference hx hTarget hRig
  linarith only [hSep,(abs_le.mp hCenter).1]

/-- The initial weight is bounded either by source rigidity at the anchor or by
the ordering on the exterior side from which the process must cross the cutoff. -/
theorem shortRange_cutoff_initial_le_of_source_position {ψ : ℝ → ℝ}
    (hAbs : ∀ x, |ψ x| ≤ |x|) (hSide : ∀ x ≥ 0, ψ x ≤ 0)
    {x E : ℝ} (hE : 0 ≤ E) (hX : |x| ≤ E ∨ 0 ≤ x) : ψ x ≤ E := by
  rcases hX with hX | hX
  · exact (le_abs_self _).trans ((hAbs x).trans hX)
  · exact (hSide x hX).trans hE

end LevyProbe
