module

public import Gaussian.GOEAtomProduct

/-! Full atomic assignments are ordered embeddings of the inserted labels into
matrix eigenvalue coordinates. -/

@[expose] public section

noncomputable section

open Equiv Filter MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- The occupied coordinate of each atom is specified by an ordered injection. -/
def goeAtomAssignment {n k : ℕ} (ρ : Fin k ↪ Fin n) (i : Fin n) : Option (Fin k) :=
  if h : ∃ j, ρ j = i then some (Classical.choose h) else none

@[simp] theorem goeAtomAssignment_eq_some_iff {n k : ℕ} (ρ : Fin k ↪ Fin n) (i : Fin n) (j : Fin k) :
    goeAtomAssignment ρ i = some j ↔ ρ j = i := by
  unfold goeAtomAssignment
  split_ifs with h
  · have hs := Classical.choose_spec h
    constructor
    · intro hj
      exact (congrArg ρ (Option.some.inj hj)).symm.trans hs
    · intro hj
      exact congrArg some (ρ.injective (hs.trans hj.symm))
  · constructor
    · intro h'
      cases h'
    · intro hj
      exact False.elim (h ⟨j,hj⟩)

/-- An assignment is full if each inserted label occurs exactly once. -/
def IsFullGOEAtomAssignment {n k : ℕ} (σ : Fin n → Option (Fin k)) : Prop :=
  ∀ j : Fin k, ∃! i, σ i = some j

/-- A full assignment and an ordered injection carry the same label positions. -/
def goeAtomFullAssignmentEquiv (n k : ℕ) :
    (Fin k ↪ Fin n) ≃ {σ : Fin n → Option (Fin k) // IsFullGOEAtomAssignment σ} := by
  classical
  let pos (s : {σ : Fin n → Option (Fin k) // IsFullGOEAtomAssignment σ}) (j : Fin k) :=
    Classical.choose (s.2 j).exists
  have hp (s : {σ : Fin n → Option (Fin k) // IsFullGOEAtomAssignment σ}) (j : Fin k) :
      s.1 (pos s j) = some j := Classical.choose_spec (s.2 j).exists
  have hFull (r : Fin k ↪ Fin n) : IsFullGOEAtomAssignment (goeAtomAssignment r) := fun j =>
    ⟨r j,(goeAtomAssignment_eq_some_iff _ _ _).2 rfl,fun _ hi =>
      (goeAtomAssignment_eq_some_iff _ _ _).1 hi |>.symm⟩
  let inv (s : {σ : Fin n → Option (Fin k) // IsFullGOEAtomAssignment σ}) : Fin k ↪ Fin n :=
    ⟨pos s,fun i j h => Option.some.inj ((hp s i).symm.trans ((congrArg s.1 h).trans (hp s j)))⟩
  refine
    { toFun := fun r => ⟨goeAtomAssignment r, hFull r⟩
      invFun := inv
      left_inv := ?_
      right_inv := ?_ }
  · intro ρ
    apply Function.Embedding.ext
    intro j
    let s : {σ : Fin n → Option (Fin k) // IsFullGOEAtomAssignment σ} := ⟨goeAtomAssignment ρ,hFull ρ⟩
    change pos s j = ρ j
    exact ((goeAtomAssignment_eq_some_iff ρ (pos s j) j).1 (hp s j)).symm
  · intro σ
    apply Subtype.ext
    funext i
    change goeAtomAssignment (inv σ) i = σ.1 i
    cases hs : σ.1 i with
    | none =>
      cases ht : goeAtomAssignment (inv σ) i with
      | none => rfl
      | some j =>
        have hi : pos σ j = i := (goeAtomAssignment_eq_some_iff _ _ _).1 ht
        have hc := (congrArg σ.1 hi).symm.trans (hp σ j)
        rw [hs] at hc
        cases hc
    | some j =>
      apply (goeAtomAssignment_eq_some_iff _ _ _).2
      exact (σ.2 j).unique (hp σ j) hs

@[simp] theorem goeAtomCount_assignment {n k : ℕ} (ρ : Fin k ↪ Fin n) :
    goeAtomCount (goeAtomAssignment ρ) = k := by
  unfold goeAtomCount
  have h : (Finset.univ.filter fun i => (goeAtomAssignment ρ i).isSome) =
      (Finset.univ : Finset (Fin k)).map ρ := by
    apply Finset.ext
    intro i
    constructor
    · intro hi
      obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
      exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,(goeAtomAssignment_eq_some_iff _ _ _).1 hj⟩
    · intro hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rw [(goeAtomAssignment_eq_some_iff _ _ _).2 rfl]
      rfl
  rw [h,Finset.card_map,Finset.card_univ,Fintype.card_fin]

/-- At maximal occupancy, having no repeated label implies fullness. -/
theorem isFullGOEAtomAssignment_of_count_eq_of_unique {n k : ℕ}
    (σ : Fin n → Option (Fin k)) (hCount : goeAtomCount σ = k)
    (hUnique : ∀ i j l, σ i = some l → σ j = some l → i = j) :
    IsFullGOEAtomAssignment σ := by
  let s := (Finset.univ : Finset (Fin n)).filter fun i => (σ i).isSome
  let label (i : s) : Fin k := (σ i).get (Finset.mem_filter.mp i.2).2
  have hl (i : s) : σ i = some (label i) := (Option.some_get _).symm
  have hInj : Function.Injective label := by
    intro i j h
    exact Subtype.ext (hUnique i j (label i) (hl i) ((hl j).trans (congrArg some h.symm)))
  have hCard : Fintype.card s = Fintype.card (Fin k) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact hCount
  have hSurj := ((Fintype.bijective_iff_injective_and_card label).2 ⟨hInj,hCard⟩).2
  intro j
  obtain ⟨i,hi⟩ := hSurj j
  have hi' : σ i = some j := (hl i).trans (congrArg some hi)
  exact ⟨i,hi',fun l hl' => hUnique _ _ _ hl' hi'⟩

/-- `universalityperturbation2`: the leading atom coefficient is the
sum over ordered positions of the atoms. Repeated labels contribute zero
because the test vanishes on tuples with a tie. -/
theorem sum_goeAtomCount_eq_sum_embedding {n k : ℕ} (a : Fin k → ℝ)
    (f : (Fin n → ℝ) → ℝ) (hTie : ∀ x, ¬Function.Injective x → f x = 0) :
    (∑ σ : Fin n → Option (Fin k), if goeAtomCount σ = k then
      ∫ x, f x ∂(Measure.pi fun i => goeAtomFactor a (σ i)) else 0) =
      ∑ ρ : Fin k ↪ Fin n, ∫ x, f x ∂(Measure.pi fun i => goeAtomFactor a (goeAtomAssignment ρ i)) := by
  classical
  let I (σ : Fin n → Option (Fin k)) := ∫ x, f x ∂(Measure.pi fun i => goeAtomFactor a (σ i))
  have hCount {σ : Fin n → Option (Fin k)} (h : IsFullGOEAtomAssignment σ) :
      goeAtomCount σ = k := by
    let e := goeAtomFullAssignmentEquiv n k
    let s : {σ : Fin n → Option (Fin k) // IsFullGOEAtomAssignment σ} := ⟨σ,h⟩
    have hs := congrArg Subtype.val (e.apply_symm_apply s)
    change goeAtomAssignment (e.symm s) = σ at hs
    rw [← hs,goeAtomCount_assignment]
  have hZero {σ : Fin n → Option (Fin k)} (h : goeAtomCount σ = k)
      (hn : ¬IsFullGOEAtomAssignment σ) : I σ = 0 := by
    have hh : ¬∀ i j l, σ i = some l → σ j = some l → i = j :=
      fun hU => hn (isFullGOEAtomAssignment_of_count_eq_of_unique σ h hU)
    push Not at hh
    obtain ⟨i,j,l,hi,hj,hne⟩ := hh
    have hA (r : Fin n) (hr : σ r = some l) :
        ∀ᵐ x ∂(Measure.pi fun i => goeAtomFactor a (σ i)), x r = a l := by
      have hAtom : ∀ᵐ x ∂goeAtomFactor a (σ r), x = a l := by simp [hr,goeAtomFactor]
      exact (Measure.tendsto_eval_ae_ae (μ := fun i : Fin n => goeAtomFactor a (σ i)) (i := r)).eventually hAtom
    have hEq : ∀ᵐ x ∂(Measure.pi fun i => goeAtomFactor a (σ i)), f x = 0 := by
      filter_upwards [hA i hi,hA j hj] with x hx hy
      exact hTie x (fun hInj => hne (hInj (hx.trans hy.symm)))
    unfold I
    rw [integral_congr_ae hEq,integral_zero]
  change (∑ σ, if goeAtomCount σ = k then I σ else 0) = ∑ ρ, I (goeAtomAssignment ρ)
  calc
    _ = ∑ σ, if IsFullGOEAtomAssignment σ then I σ else 0 := by
      apply Finset.sum_congr rfl
      intro σ _
      by_cases h : IsFullGOEAtomAssignment σ
      · simp [h,hCount h]
      · by_cases hc : goeAtomCount σ = k
        · simp [h,hc,hZero hc h]
        · simp [h,hc]
    _ = ∑ σ : {σ : Fin n → Option (Fin k) // IsFullGOEAtomAssignment σ}, I σ.1 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _
    _ = _ := ((goeAtomFullAssignmentEquiv n k).sum_comp
      (fun σ : {σ : Fin n → Option (Fin k) // IsFullGOEAtomAssignment σ} => I σ.1)).symm

end LevyProbe
