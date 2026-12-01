module

public import Gaussian.ShortRangeUniformFiniteSpeed

/-! The original three index criteria imply the two-time buffered case split. -/

@[expose] public section

namespace LevyProbe

/-- The three alternatives of LSY Theorem 4.1 all enter the two-time estimate
when the final bulk band is wider than the inner speed cutoff. -/
theorem shortRange_finiteSpeed_target_of_threeCriteria {n : ℕ} (a b : Fin n)
    {center core middle speed : ℕ} (hCore : speed ≤ core) (hMiddle : core ≤ middle) :
    let d (i : Fin n) := Nat.dist i.val center
    let opposite :=
      (a.val ≤ center ∧ center ≤ b.val) ∨ (b.val ≤ center ∧ center ≤ a.val)
    ((d a ≤ core ∧ 2*speed < Nat.dist a.val b.val) ∨
      (d b ≤ core ∧ 2*speed < Nat.dist a.val b.val) ∨
      (core < d a ∧ core < d b ∧ opposite)) →
    ((d a ≤ middle ∧ 2*speed < Nat.dist a.val b.val) ∨
      (middle < d a ∧ (d b ≤ core ∨ opposite))) := by
  intro d opposite h
  rcases h with ⟨ha,hfar⟩ | ⟨hb,hfar⟩ | ⟨ha,hb,hop⟩
  · exact Or.inl ⟨ha.trans hMiddle,hfar⟩
  · by_cases h : d a ≤ middle
    · exact Or.inl ⟨h,hfar⟩
    · exact Or.inr ⟨lt_of_not_ge h,Or.inl hb⟩
  · by_cases h : d a ≤ middle
    · apply Or.inl
      refine ⟨h,?_⟩
      have hadd : Nat.dist a.val b.val = d a+d b := by
        dsimp only [d,opposite] at *
        rcases hop with ⟨ha,hb⟩ | ⟨hb,ha⟩ <;> unfold Nat.dist <;> omega
      omega
    · exact Or.inr ⟨lt_of_not_ge h,Or.inr hop⟩

end LevyProbe
