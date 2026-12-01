module

public import Gaussian.ShortRangeFiniteSpeedCriteria

/-! Deterministic rank choices for the interior and exterior starting labels. -/

@[expose] public section

namespace LevyProbe

/-- The anchored alternatives from LSY Lemma 4.2 provide a common center,
two plateau guards, and a target witness inside the enlarged classical band.
An exterior source stays on the less heavily weighted side of the chosen cut. -/
theorem exists_shortRange_cutoffRankWitnesses {n : ℕ} (source target : Fin n)
    {center middle outer speed guard distance lower upper : ℕ}
    (hLeft : lower+guard+outer ≤ center)
    (hRight : center+outer+guard ≤ upper) (hSize : upper < n)
    (hDistance : distance ≤ guard) (hSpeed : distance ≤ speed)
    (hBuffer : middle+2*distance ≤ outer) :
    let opposite :=
      (source.val ≤ center ∧ center ≤ target.val) ∨
      (target.val ≤ center ∧ center ≤ source.val)
    ((Nat.dist source.val center ≤ outer ∧ speed < Nat.dist source.val target.val) ∨
      (outer < Nat.dist source.val center ∧ (Nat.dist target.val center ≤ middle ∨ opposite))) →
    ∃ anchor l r witness : Fin n,
      lower ≤ l.val ∧ r.val ≤ upper ∧ l.val+guard = anchor.val ∧ anchor.val+guard = r.val ∧
      ((witness.val+distance = anchor.val ∧ target ≤ witness ∧
          (source = anchor ∨ anchor.val+distance ≤ source.val)) ∨
        (anchor.val+distance = witness.val ∧ witness ≤ target ∧
          (source = anchor ∨ source.val+distance ≤ anchor.val))) := by
  intro opposite hCase
  have hConstruct (a : ℕ) (haLeft : center-outer ≤ a) (haRight : a ≤ center+outer)
      (hOrientation : (target.val+distance ≤ a ∧ (source.val = a ∨ a+distance ≤ source.val)) ∨
        (a+distance ≤ target.val ∧ (source.val = a ∨ source.val+distance ≤ a))) :
      ∃ anchor l r witness : Fin n,
        lower ≤ l.val ∧ r.val ≤ upper ∧ l.val+guard = anchor.val ∧ anchor.val+guard = r.val ∧
        ((witness.val+distance = anchor.val ∧ target ≤ witness ∧
            (source = anchor ∨ anchor.val+distance ≤ source.val)) ∨
          (anchor.val+distance = witness.val ∧ witness ≤ target ∧
            (source = anchor ∨ source.val+distance ≤ anchor.val))) := by
    let anchor : Fin n := ⟨a,by omega⟩
    let l : Fin n := ⟨a-guard,by omega⟩
    let r : Fin n := ⟨a+guard,by omega⟩
    have hInit (h : source.val = a) : source = anchor := Fin.ext h
    rcases hOrientation with ⟨hT,hSource⟩ | ⟨hT,hSource⟩
    · let witness : Fin n := ⟨a-distance,by omega⟩
      refine ⟨anchor,l,r,witness,?_,?_,?_,rfl,Or.inl ⟨?_,?_,hSource.imp hInit id⟩⟩
      all_goals dsimp only [anchor,l,r,witness]
      · omega
      · omega
      · omega
      · omega
      · change target.val ≤ a-distance
        omega
    · let witness : Fin n := ⟨a+distance,by omega⟩
      refine ⟨anchor,l,r,witness,?_,?_,?_,rfl,Or.inr ⟨rfl,?_,hSource.imp hInit id⟩⟩
      all_goals dsimp only [anchor,l,r,witness]
      · omega
      · omega
      · omega
      · exact hT
  rcases hCase with ⟨hNear,hFar⟩ | ⟨hFar,hTarget⟩
  · apply hConstruct source.val
    · unfold Nat.dist at hNear
      omega
    · unfold Nat.dist at hNear
      omega
    · unfold Nat.dist at hFar
      by_cases h : target.val ≤ source.val
      · exact Or.inl ⟨by omega,Or.inl rfl⟩
      · exact Or.inr ⟨by omega,Or.inl rfl⟩
  · unfold Nat.dist at hFar
    by_cases h : center ≤ source.val
    · apply hConstruct (center+middle+distance)
      · omega
      · omega
      · have hTo : target.val ≤ center+middle := by
          rcases hTarget with hT | hT
          · unfold Nat.dist at hT
            omega
          · dsimp only [opposite] at hT
            omega
        exact Or.inl ⟨by omega,Or.inr (by omega)⟩
    · apply hConstruct (center-(middle+distance))
      · omega
      · omega
      · have hTo : center-middle ≤ target.val := by
          rcases hTarget with hT | hT
          · unfold Nat.dist at hT
            omega
          · dsimp only [opposite] at hT
            omega
        exact Or.inr ⟨by omega,Or.inr (by omega)⟩

end LevyProbe
