module

public import Gaussian.ShortRangeCutoffRankWitnesses

/-! The two rank witnesses on opposite sides of the anchored cutoff. -/

@[expose] public section

set_option autoImplicit false

namespace LevyProbe

/-- A cutoff geometry for one anchored entry. Both target and initial source witnesses
are in the same classical regularity band as the two plateau guards. -/
structure ShortRangeOrientedCutoffWitnesses {n : ℕ} (source target : Fin n)
    (left right outerLeft outerRight driftRadius guard distance : ℕ) where
  anchor : Fin n
  leftGuard : Fin n
  rightGuard : Fin n
  targetWitness : Fin n
  sourceWitness : Fin n
  reverse : Bool
  leftInKernel : left ≤ leftGuard.val
  rightInKernel : rightGuard.val ≤ right
  leftMargin : outerLeft+driftRadius ≤ leftGuard.val
  rightMargin : rightGuard.val+driftRadius ≤ outerRight
  guardLeft : leftGuard ≤ anchor
  guardRight : anchor ≤ rightGuard
  leftDistance : Nat.dist leftGuard.val anchor.val = guard
  rightDistance : Nat.dist rightGuard.val anchor.val = guard
  targetInGuards : leftGuard ≤ targetWitness ∧ targetWitness ≤ rightGuard
  sourceInGuards : leftGuard ≤ sourceWitness ∧ sourceWitness ≤ rightGuard
  targetDistance : Nat.dist targetWitness.val anchor.val = distance
  sourceDistance : Nat.dist sourceWitness.val anchor.val = distance
  sourceOrder : source = anchor ∨
    (if reverse then sourceWitness ≤ anchor ∧ source ≤ sourceWitness
     else anchor ≤ sourceWitness ∧ sourceWitness ≤ source)
  targetOrder : if reverse then anchor ≤ targetWitness ∧ targetWitness ≤ target
    else targetWitness ≤ anchor ∧ target ≤ targetWitness

/-- The two source alternatives give the witnesses by integer arithmetic, including
the exterior source case where the source itself need not lie in the bulk band. -/
theorem exists_shortRange_orientedCutoffWitnesses {n : ℕ} (source target : Fin n)
    {center middle outer speed guard distance left right outerLeft outerRight driftRadius : ℕ}
    (hLeft : max left (outerLeft+driftRadius)+guard+outer ≤ center)
    (hRight : center+outer+guard ≤ min right (outerRight-driftRadius))
    (hSize : min right (outerRight-driftRadius) < n)
    (hDistance : distance ≤ guard) (hSpeed : distance ≤ speed)
    (hBuffer : middle+2*distance ≤ outer)
    (hCase : (Nat.dist source.val center ≤ outer ∧ speed < Nat.dist source.val target.val) ∨
      (outer < Nat.dist source.val center ∧ (Nat.dist target.val center ≤ middle ∨
        (source.val ≤ center ∧ center ≤ target.val) ∨ (target.val ≤ center ∧ center ≤ source.val)))) :
    Nonempty (ShortRangeOrientedCutoffWitnesses source target left right outerLeft outerRight
      driftRadius guard distance) := by
  obtain ⟨a,l,r,w,hl,hr,hla,har,hOr⟩ :=
    exists_shortRange_cutoffRankWitnesses source target hLeft hRight hSize hDistance hSpeed hBuffer hCase
  have hlKernel : left ≤ l.val := (le_max_left _ _).trans hl
  have hrKernel : r.val ≤ right := hr.trans (min_le_left _ _)
  have hlMargin : outerLeft+driftRadius ≤ l.val := (le_max_right _ _).trans hl
  have hrPre := hr.trans (min_le_right right (outerRight-driftRadius))
  have hrPrePos : driftRadius ≤ outerRight := by
    have h := hRight.trans (min_le_right right (outerRight-driftRadius))
    have hSum : driftRadius ≤ center := by omega
    omega
  have hrMargin : r.val+driftRadius ≤ outerRight := by omega
  have hLag : l.val ≤ a.val := by omega
  have hRag : a.val ≤ r.val := by omega
  have hld : Nat.dist l.val a.val = guard := by rw [Nat.dist_eq_sub_of_le hLag]; omega
  have hrd : Nat.dist r.val a.val = guard := by rw [Nat.dist_eq_sub_of_le_right hRag]; omega
  rcases hOr with ⟨hCross,hTarget,hSource⟩ | ⟨hCross,hTarget,hSource⟩
  · let v : Fin n := ⟨a.val+distance,by have := r.isLt; omega⟩
    have hwa : w.val ≤ a.val := by omega
    have hav : a.val ≤ v.val := by dsimp only [v]; omega
    refine ⟨⟨a,l,r,w,v,false,hlKernel,hrKernel,hlMargin,hrMargin,hLag,hRag,hld,hrd,
      ⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,⟨hwa,hTarget⟩⟩⟩
    · change l.val ≤ w.val
      omega
    · change w.val ≤ r.val
      omega
    · change l.val ≤ a.val+distance
      omega
    · change a.val+distance ≤ r.val
      omega
    · rw [Nat.dist_eq_sub_of_le hwa]
      omega
    · rw [Nat.dist_eq_sub_of_le_right hav]
      change a.val+distance-a.val = distance
      omega
    · exact hSource.imp id (fun h => ⟨hav,h⟩)
  · let v : Fin n := ⟨a.val-distance,by have := a.isLt; omega⟩
    have haw : a.val ≤ w.val := by omega
    have hva : v.val ≤ a.val := Nat.sub_le _ _
    refine ⟨⟨a,l,r,w,v,true,hlKernel,hrKernel,hlMargin,hrMargin,hLag,hRag,hld,hrd,
      ⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,⟨haw,hTarget⟩⟩⟩
    · change l.val ≤ w.val
      omega
    · change w.val ≤ r.val
      omega
    · change l.val ≤ a.val-distance
      omega
    · change a.val-distance ≤ r.val
      omega
    · rw [Nat.dist_eq_sub_of_le_right haw]
      omega
    · rw [Nat.dist_eq_sub_of_le hva]
      change a.val-(a.val-distance) = distance
      omega
    · refine hSource.imp id (fun h => ⟨hva,?_⟩)
      change source.val ≤ a.val-distance
      omega

end LevyProbe
