module

public import Gaussian.ShortRangeCutoffInitialRank
public import Gaussian.ShortRangeCutoffBandSafety

/-! Uniform original rigidity yields the window event for the chosen oriented cutoff. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped NNReal

namespace LevyProbe

/-- Uniform rigidity and classical spacing imply every actual stopping
inequality once the two guard ranks and the distant rank witness are selected.
The initial weight uses rigidity at the source or the exterior-side witness. -/
theorem ae_shortRangeCutoffSafe_of_uniform_rank_geometry {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {U : ℝ≥0} {outerLeft outerRight : ℕ}
    (anchor l r source target witness sourceWitness : Fin n) (reverse : Bool)
    (x reference F : ℝ → Ω → Fin n → ℝ) (θ : ℝ → Ω → ℝ) (good : Set Ω)
    (hl : l ≤ anchor) (hr : anchor ≤ r)
    {halfWidth plateau margin N C S E H ν distance offset : ℝ}
    (hN : 0 < N) (hC : 0 < C) (hν : 0 ≤ ν) (hDist : 0 ≤ distance)
    {ψ : ℝ → ℝ} (hAbs : ∀ y, |ψ y| ≤ |y|)
    (hSide : ∀ y, (if reverse then y ≤ 0 else 0 ≤ y) → ψ y ≤ 0)
    (hWeight : ∀ {d y : ℝ}, 0 ≤ d → (if reverse then d ≤ y else y ≤ -d) → min d halfWidth ≤ ψ y)
    (hAnchor : anchor.val ∈ Icc outerLeft outerRight)
    (hLeft : l.val ∈ Icc outerLeft outerRight) (hRight : r.val ∈ Icc outerLeft outerRight)
    (hWitness : witness.val ∈ Icc outerLeft outerRight)
    (hInitialWitness : sourceWitness.val ∈ Icc outerLeft outerRight)
    (hPositionL : N*C*(plateau+margin+E+offset) ≤ (Nat.dist l.val anchor.val:ℝ))
    (hPositionR : N*C*(plateau+margin+E+offset) ≤ (Nat.dist r.val anchor.val:ℝ))
    (hPositionTarget : N*C*(distance+E+offset) ≤ (Nat.dist witness.val anchor.val:ℝ))
    (hPositionSource : N*C*(E+offset) ≤ (Nat.dist sourceWitness.val anchor.val:ℝ))
    (hSource : source = anchor ∨ (if reverse then sourceWitness ≤ anchor ∧ source ≤ sourceWitness
      else anchor ≤ sourceWitness ∧ sourceWitness ≤ source))
    (hTarget : if reverse then anchor ≤ witness ∧ witness ≤ target
      else witness ≤ anchor ∧ target ≤ witness)
    (hGeometry : ∀ᵐ w ∂P, w ∈ good → ∀ t ∈ Icc (0:ℝ) U,
      Monotone (x t w) ∧ Monotone (reference t w) ∧ |reference t w anchor| ≤ offset ∧
      (∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |x t w i-reference t w i| ≤ E) ∧
      (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
        |reference t w i-reference t w j| ≤ S*(Nat.dist i.val j.val:ℝ)) ∧
      (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
        (Nat.dist i.val j.val:ℝ) ≤ N*C*|reference t w i-reference t w j|) ∧
      ∀ i : Fin n, l < i → i < r → |F t w i-θ t w| ≤ H) :
    ∀ᵐ w ∂P, w ∈ good → ∀ t ∈ Icc (0:ℝ) U,
      shortRangeCutoffSafe outerLeft outerRight l r source target ψ (-plateau) plateau margin N C S E H ν
        (E+offset) (ν*min distance halfWidth) (x 0 w) (x t w) (reference t w) (F t w) (θ t w) := by
  filter_upwards [hGeometry] with w hw hGood t ht
  obtain ⟨hX0,hRef0,hCenter0,hRig0,_,hLower0,_⟩ :=
    hw hGood 0 (left_mem_Icc.2 (NNReal.coe_nonneg U))
  obtain ⟨hX,hRef,hCenter,hRig,hUpper,hLower,hForce⟩ := hw hGood t ht
  have hInit := shortRange_cutoff_initial_le_of_rank (x 0 w) (reference 0 w) hX0 hRef0
    source anchor sourceWitness hN hC hCenter0 (hRig0 anchor hAnchor) (hRig0 sourceWitness hInitialWitness)
    (hLower0 sourceWitness anchor hInitialWitness hAnchor) hPositionSource reverse hAbs hSide hSource
  refine shortRangeCutoffSafe_of_rank_witnesses anchor l r source target witness ψ
    (x 0 w) (x t w) (reference t w) (F t w) (θ t w) hX hRef hl hr hN hC hCenter
    hAnchor hLeft hRight hWitness hRig hUpper hLower hPositionL hPositionR hPositionTarget ?_ hForce hInit
  cases reverse
  · exact Or.inl ⟨hTarget.1,hTarget.2,fun _ hy => mul_le_mul_of_nonneg_left (hWeight hDist hy) hν⟩
  · exact Or.inr ⟨hTarget.1,hTarget.2,fun _ hy => mul_le_mul_of_nonneg_left (hWeight hDist hy) hν⟩

end LevyProbe
