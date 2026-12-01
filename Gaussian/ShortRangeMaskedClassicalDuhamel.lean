module

public import Gaussian.ShortRangeClassicalReflectedDuhamel
public import Gaussian.ShortRangeDiscardedMass
public import Gaussian.ShortRangeCutoffCrossing
import Mathlib.Tactic.Positivity

/-! The conditional far-entry comparison for two actual LSY cutoff kernels. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped Matrix

namespace LevyProbe

/-- `universalityperturbation2`: shorter-cutoff tails through corridors between the
observed endpoint ranks, rigidity in a larger classical window, and a jump separation
condition give the long-cutoff Duhamel bound in either label direction.
The smaller cutoff controls the discarded rate sum, while the anchor
separation controls the individual long crossing rate. -/
theorem ShortRangeKernelOn.abs_entry_le_of_masked_classical_duhamel_crossings {n : ℕ} {a b : ℝ}
    {z reference : ℝ → Fin n → ℝ} (bulkLeft bulkRight : Fin n)
    {small large outerLeft outerRight : ℕ} {scale mesh rigidity leakage : ℝ}
    (hSmall : 0 < small) (hCutoffs : small ≤ large)
    (hOuterLeft : outerLeft+large ≤ bulkLeft.val) (hOuterRight : bulkRight.val+large ≤ outerRight)
    (hScale : 0 ≤ scale) (hMesh : 0 < mesh) (hLeak : 0 ≤ leakage)
    (hError : 4*rigidity ≤ mesh*(small:ℝ))
    (hZ : ∀ i, ContinuousOn (fun t => z t i) (Icc a b)) (hOrder : ∀ t ∈ Icc a b, StrictMono (z t))
    (hRigid : ∀ t ∈ Icc a b, ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |z t i-reference t i| ≤ rigidity)
    (hSpacing : ∀ t ∈ Icc a b, ∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight →
      j.val ∈ Icc outerLeft outerRight → mesh*(Nat.dist i.val j.val : ℝ) ≤ |reference t i-reference t j|)
    {U V : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hU : ShortRangeKernelOn (fun t => shortRangeIndexRate bulkLeft.val bulkRight.val small scale (z t)) a b U)
    (hV : ShortRangeKernelOn (fun t => shortRangeIndexRate bulkLeft.val bulkRight.val large scale (z t)) a b V)
    (source target : Fin n) (hSource : source ∈ Icc bulkLeft bulkRight) (hTarget : target ∈ Icc bulkLeft bulkRight)
    (steps step speedRadius : ℕ) (hStep : speedRadius < step)
    (hRoom : (steps+1)*step ≤ Nat.dist source.val target.val)
    (hSeparation : 4*rigidity ≤ mesh*((step-speedRadius : ℕ):ℝ))
    {s t : ℝ} (hst : (s,t) ∈ shortRangeTimeTriangle a b)
    (hCross : ∀ p ∈ shortRangeTimeTriangle s t, ∀ l ∈ uIcc source target, ∀ r ∈ uIcc source target,
      l ≤ r → speedRadius < Nat.dist l.val r.val → ∀ i j : Fin n,
        (i ≤ l ∧ r ≤ j) ∨ (r ≤ i ∧ j ≤ l) → |U p.1 p.2 i j| ≤ leakage) :
    let tailMass := 16*scale/(mesh^2*(small:ℝ))
    let gap := scale*(4/mesh^2)*(((step-speedRadius : ℕ):ℝ)^2)⁻¹
    |V s t source target| ≤ (leakage + (leakage*tailMass+gap)*(t-s)) * Real.exp (tailMass*(t-s)) +
      (tailMass*(t-s))^(steps+1)/((steps+1).factorial:ℝ) := by
  let A (u : ℝ) := shortRangeIndexRate bulkLeft.val bulkRight.val small scale (z u)
  let R (u : ℝ) := shortRangeIndexDiscardedRate bulkLeft.val bulkRight.val small large scale (z u)
  let tailMass := 16*scale/(mesh^2*(small:ℝ))
  have hMass : 0 ≤ tailMass := by dsimp only [tailMass]; positivity
  have hEq : (fun u i j => A u i j + R u i j) =
      (fun u => shortRangeIndexRate bulkLeft.val bulkRight.val large scale (z u)) := by
    funext u i j
    exact (shortRangeIndexRate_eq_small_add_discarded hCutoffs scale (z u) i j).symm
  have hInterval : Icc s t ⊆ Icc a b := Icc_subset_Icc hst.1 hst.2.2
  have hSelf : (s,t) ∈ shortRangeTimeTriangle s t := ⟨le_rfl,hst.2.1,le_rfl⟩
  have hOrder' (u : ℝ) (hu : u ∈ Icc s t) := hOrder u (hInterval hu)
  have hZ' (i : Fin n) := (hZ i).mono hInterval
  have hUU := (hU.restrict_end hst.2.2).restrict_start hst.1
  have hVV := (hV.restrict_end hst.2.2).restrict_start hst.1
  have hV' : ShortRangeKernelOn (fun u i j => A u i j+R u i j) s t V := hEq.symm ▸ hVV
  have hAC := continuousOn_shortRangeIndexRate z hZ' hOrder' bulkLeft.val bulkRight.val small scale
  have hRC := continuousOn_shortRangeIndexDiscardedRate z hZ' hOrder' bulkLeft.val bulkRight.val small large scale
  have hAS (u : ℝ) (_ : u ∈ Icc s t) := shortRangeIndexRate_comm bulkLeft.val bulkRight.val small scale (z u)
  have hRS (u : ℝ) (_ : u ∈ Icc s t) := shortRangeIndexDiscardedRate_comm bulkLeft.val bulkRight.val small large scale (z u)
  have hAR (u : ℝ) (_ : u ∈ Icc s t) := shortRangeIndexRate_nonneg bulkLeft.val bulkRight.val small hScale (z u)
  have hRR (u : ℝ) (_ : u ∈ Icc s t) := shortRangeIndexDiscardedRate_nonneg bulkLeft.val bulkRight.val small large hScale (z u)
  have hRB (u : ℝ) (_ : u ∈ Icc s t) (i j : Fin n) (_ : i ≠ j) : R u i j ≤ scale*((z u i-z u j)^2)⁻¹ := by
    unfold R shortRangeIndexDiscardedRate
    split
    · exact le_rfl
    · positivity
  have hRN (u : ℝ) (hu : u ∈ Icc s t) : MatrixAbsSumBound (shortRangeGeneratorMatrix (R u)) tailMass :=
    shortRangeIndexDiscardedGenerator_absSumBound hSmall hOuterLeft hOuterRight hScale hMesh hError (z u) (reference u)
      (hRigid u (hInterval hu)) (hSpacing u (hInterval hu))
  have hIn (i : Fin n) (hi : i ∈ Icc bulkLeft bulkRight) : i.val ∈ Icc outerLeft outerRight := by
    exact ⟨by have := hi.1; change bulkLeft.val ≤ i.val at this; omega,
      by have := hi.2; change i.val ≤ bulkRight.val at this; omega⟩
  rcases le_total source target with hST | hTS
  · have hRoom' : source.val+(steps+1)*step ≤ target.val := by
      rw [Nat.dist_eq_sub_of_le hST] at hRoom
      omega
    have hS (k : Fin n) (hk : k ∈ Icc source target) : k ∈ Icc bulkLeft bulkRight :=
      ⟨hSource.1.trans hk.1,hk.2.trans hTarget.2⟩
    exact hUU.abs_entry_le_of_classical_bulk_corridor hV' hAC hRC hAS hRS hAR hRR
      source target steps step speedRadius hStep hRoom' z hOrder' reference hMesh hScale hMass hLeak hSeparation
      (fun u hu i hi => hRigid u (hInterval hu) i (hIn i (hS i hi)))
      (fun u hu l hl r hr => hSpacing u (hInterval hu) l r (hIn l (hS l hl)) (hIn r (hS r hr))) hRB hRN
      (fun p hp l hl r hr hlr hd i j hi hj => hCross p hp l
        (by simpa only [uIcc_of_le hST] using hl) r (by simpa only [uIcc_of_le hST] using hr)
        hlr hd i j (Or.inl ⟨hi,hj⟩)) hSelf
  · have hRoom' : target.val+(steps+1)*step ≤ source.val := by
      rw [Nat.dist_eq_sub_of_le_right hTS] at hRoom
      omega
    have hS (k : Fin n) (hk : k ∈ Icc target source) : k ∈ Icc bulkLeft bulkRight :=
      ⟨hTarget.1.trans hk.1,hk.2.trans hSource.2⟩
    exact hUU.abs_entry_le_of_classical_reflected_duhamel_corridor hV' hAC hRC hAS hRS hAR hRR
      source target steps step speedRadius hStep hRoom' z hOrder' reference hMesh hScale hMass hLeak hSeparation
      (fun u hu i hi => hRigid u (hInterval hu) i (hIn i (hS i hi)))
      (fun u hu l hl r hr => hSpacing u (hInterval hu) l r (hIn l (hS l hl)) (hIn r (hS r hr))) hRB hRN
      (fun p hp l hl r hr hlr hd i j hi hj => hCross p hp l
        (by simpa only [uIcc_of_ge hTS] using hl) r (by simpa only [uIcc_of_ge hTS] using hr)
        hlr hd i j (Or.inr ⟨hi,hj⟩)) hSelf

/-- `universalityperturbation2`: actual shorter-cutoff tails at bulk
anchors, rigidity in a larger classical window, and a jump separation
condition give the long-cutoff Duhamel bound in either label direction.
The smaller cutoff controls the discarded rate sum, while the anchor
separation controls the individual long crossing rate. -/
theorem ShortRangeKernelOn.abs_entry_le_of_masked_classical_duhamel {n : ℕ} {a b : ℝ}
    {z reference : ℝ → Fin n → ℝ} (bulkLeft bulkRight : Fin n)
    {small large outerLeft outerRight : ℕ} {scale mesh rigidity leakage : ℝ}
    (hSmall : 0 < small) (hCutoffs : small ≤ large)
    (hOuterLeft : outerLeft+large ≤ bulkLeft.val) (hOuterRight : bulkRight.val+large ≤ outerRight)
    (hScale : 0 ≤ scale) (hMesh : 0 < mesh) (hLeak : 0 ≤ leakage)
    (hError : 4*rigidity ≤ mesh*(small:ℝ))
    (hZ : ∀ i, ContinuousOn (fun t => z t i) (Icc a b)) (hOrder : ∀ t ∈ Icc a b, StrictMono (z t))
    (hRigid : ∀ t ∈ Icc a b, ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |z t i-reference t i| ≤ rigidity)
    (hSpacing : ∀ t ∈ Icc a b, ∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight →
      j.val ∈ Icc outerLeft outerRight → mesh*(Nat.dist i.val j.val : ℝ) ≤ |reference t i-reference t j|)
    {U V : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hU : ShortRangeKernelOn (fun t => shortRangeIndexRate bulkLeft.val bulkRight.val small scale (z t)) a b U)
    (hV : ShortRangeKernelOn (fun t => shortRangeIndexRate bulkLeft.val bulkRight.val large scale (z t)) a b V)
    (source target : Fin n) (hSource : source ∈ Icc bulkLeft bulkRight) (hTarget : target ∈ Icc bulkLeft bulkRight)
    (steps step speedRadius : ℕ) (hRadius : small ≤ speedRadius) (hStep : speedRadius < step)
    (hRoom : (steps+1)*step ≤ Nat.dist source.val target.val)
    (hSeparation : 4*rigidity ≤ mesh*((step-speedRadius : ℕ):ℝ))
    {s t : ℝ} (hst : (s,t) ∈ shortRangeTimeTriangle a b)
    (hTail : ∀ p ∈ shortRangeTimeTriangle s t, ∀ k ∈ Icc bulkLeft bulkRight,
      ∀ j : Fin n, speedRadius-small < Nat.dist k.val j.val → U p.1 p.2 k j ≤ leakage) :
    let tailMass := 16*scale/(mesh^2*(small:ℝ))
    let gap := scale*(4/mesh^2)*(((step-speedRadius : ℕ):ℝ)^2)⁻¹
    |V s t source target| ≤ (leakage + (leakage*tailMass+gap)*(t-s)) * Real.exp (tailMass*(t-s)) +
      (tailMass*(t-s))^(steps+1)/((steps+1).factorial:ℝ) := by
  have hSelf : uIcc source target ⊆ Icc bulkLeft bulkRight :=
    uIcc_subset_Icc hSource hTarget
  refine ShortRangeKernelOn.abs_entry_le_of_masked_classical_duhamel_crossings bulkLeft bulkRight
    hSmall hCutoffs hOuterLeft hOuterRight hScale hMesh hLeak hError hZ hOrder hRigid hSpacing
    hU hV source target hSource hTarget steps step speedRadius hStep hRoom hSeparation hst ?_
  intro p hp l hl r hr hlr hFar i j hSide
  exact ShortRangeKernelOn.abs_entry_le_of_cutoff_anchor_tails bulkLeft bulkRight hScale hU
    ⟨hst.1.trans hp.1,hp.2.1.trans (hp.2.2.trans hst.2.2)⟩
    ⟨hp.2.1,hp.2.2.trans hst.2.2⟩ l r i j (hSelf hl) (hSelf hr) hlr hRadius hFar hSide hLeak
    (fun u hu k hk hSep => hTail (p.1,u) ⟨hp.1,hu.1,hu.2.trans hp.2.2⟩ k hk j hSep)

end LevyProbe
