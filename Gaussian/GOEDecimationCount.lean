module

public import Gaussian.GOEGUECount

/-! Finite interval counts for the even-position decimation of an ordered spectrum. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators Classical

namespace LevyProbe

/-- The coordinates of the even ranks in a sorted list of length `2*n+1`. -/
def evenRankEmbedding (n : ℕ) : Fin n ↪ Fin (2 * n + 1) where
  toFun i := ⟨2 * i.val + 1, by have := i.isLt; omega⟩
  inj' i j h := by
    apply Fin.ext
    have heq := congrArg (fun k : Fin (2 * n + 1) => k.val) h
    change 2 * i.val + 1 = 2 * j.val + 1 at heq
    omega

/-- The coordinates of the odd ranks in a sorted list of length `2*n+1`. -/
def oddRankEmbedding (n : ℕ) : Fin (n + 1) ↪ Fin (2 * n + 1) where
  toFun i := ⟨2 * i.val, by have := i.isLt; omega⟩
  inj' i j h := by
    apply Fin.ext
    have heq := congrArg (fun k : Fin (2 * n + 1) => k.val) h
    change 2 * i.val = 2 * j.val at heq
    omega

/-- Even and odd ranks partition the ordered positions. -/
def rankParityEquiv (n : ℕ) : Fin n ⊕ Fin (n + 1) ≃ Fin (2 * n + 1) :=
  Equiv.ofBijective (Sum.elim (evenRankEmbedding n) (oddRankEmbedding n)) (by
    constructor
    · intro x y h
      cases x with
      | inl i =>
        cases y with
        | inl j => exact congrArg Sum.inl ((evenRankEmbedding n).injective h)
        | inr j =>
          have ha := congrArg (fun k : Fin (2 * n + 1) => k.val) h
          change 2 * i.val + 1 = 2 * j.val at ha
          omega
      | inr i =>
        cases y with
        | inl j =>
          have ha := congrArg (fun k : Fin (2 * n + 1) => k.val) h
          change 2 * i.val = 2 * j.val + 1 at ha
          omega
        | inr j => exact congrArg Sum.inr ((oddRankEmbedding n).injective h)
    · intro i
      have hi := i.isLt
      by_cases h : i.val % 2 = 0
      · refine ⟨Sum.inr ⟨i.val / 2, by omega⟩, Fin.ext ?_⟩
        change 2 * (i.val / 2) = i.val
        omega
      · refine ⟨Sum.inl ⟨i.val / 2, by omega⟩, Fin.ext ?_⟩
        change 2 * (i.val / 2) + 1 = i.val
        omega)

/-- The count equals the sum of the coordinate membership indicators. -/
theorem coordinateCount_eq_sum {n : ℕ} (s : Set ℝ) (x : Fin n → ℝ) :
    coordinateCount s x = ∑ i : Fin n, if x i ∈ s then 1 else 0 := by
  classical
  simp [coordinateCount]

/-- A parity split preserves all coordinates and adds their counts. -/
theorem coordinateCount_eq_evenRank_add_oddRank {n : ℕ} (s : Set ℝ) (x : Fin (2 * n + 1) → ℝ) :
    coordinateCount s x = coordinateCount s (x ∘ evenRankEmbedding n) +
      coordinateCount s (x ∘ oddRankEmbedding n) := by
  classical
  simp only [coordinateCount_eq_sum]
  rw [← Equiv.sum_comp (rankParityEquiv n) (fun i => if x i ∈ s then (1 : ℕ) else 0), Fintype.sum_sum_type]
  rfl

/-- In an ordered spectrum, the count on odd ranks is at most the count on even ranks plus one. -/
theorem coordinateCount_oddRank_le_evenRank_add_one {n : ℕ} (z : Fin (2 * n + 1) → ℝ)
    (hz : Monotone z) (a b : ℝ) : coordinateCount (Icc a b) (z ∘ oddRankEmbedding n) ≤
      coordinateCount (Icc a b) (z ∘ evenRankEmbedding n) + 1 := by
  classical
  let s := @Finset.filter (Fin (n + 1)) (fun j => z (oddRankEmbedding n j) ∈ Icc a b)
    (Classical.decPred _) Finset.univ
  let t := @Finset.filter (Fin n) (fun j => z (evenRankEmbedding n j) ∈ Icc a b)
    (Classical.decPred _) Finset.univ
  have hsMem (i : Fin (n + 1)) : i ∈ s ↔ z (oddRankEmbedding n i) ∈ Icc a b := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
  have htMem (i : Fin n) : i ∈ t ↔ z (evenRankEmbedding n i) ∈ Icc a b := by
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
  change s.card ≤ t.card + 1
  by_cases hs : s.Nonempty
  · let jMax := s.max' hs
    have hmax : jMax ∈ s := s.max'_mem hs
    have hb : z (oddRankEmbedding n jMax) ≤ b := ((hsMem _).mp hmax).2
    let f (i : Fin (n + 1)) (hi : i ∈ s.erase jMax) : Fin n :=
      ⟨i.val, by
        have hlt := lt_of_le_of_ne (s.le_max' i (Finset.mem_erase.mp hi).2) (Finset.mem_erase.mp hi).1
        have hlt' : i.val < jMax.val := hlt
        have hln := jMax.isLt
        omega⟩
    have hf (i : Fin (n + 1)) (hi : i ∈ s.erase jMax) : f i hi ∈ t := by
      have hlt := lt_of_le_of_ne (s.le_max' i (Finset.mem_erase.mp hi).2) (Finset.mem_erase.mp hi).1
      have hlt' : i.val < jMax.val := hlt
      have h₁ : oddRankEmbedding n i ≤ evenRankEmbedding n (f i hi) := by
        change 2 * i.val ≤ 2 * i.val + 1
        omega
      have h₂ : evenRankEmbedding n (f i hi) ≤ oddRankEmbedding n jMax := by
        change 2 * i.val + 1 ≤ 2 * jMax.val
        omega
      have ha : a ≤ z (oddRankEmbedding n i) := ((hsMem _).mp (Finset.mem_erase.mp hi).2).1
      exact (htMem _).mpr ⟨ha.trans (hz h₁), (hz h₂).trans hb⟩
    let g (i : ↥(s.erase jMax)) : ↥t := ⟨f i i.property, hf i i.property⟩
    have hg : Function.Injective g := by
      intro i j h
      exact Subtype.ext (Fin.ext (congrArg (fun k : ↥t => k.val.val) h))
    have hcard := Finset.card_le_card_of_injective hg
    rw [Finset.card_erase_of_mem hmax] at hcard
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty]
    omega

/-- In any closed interval the full ordered count is at most twice the even-rank count plus one. -/
theorem coordinateCount_le_twice_evenRank_add_one {n : ℕ} (z : Fin (2 * n + 1) → ℝ)
    (hz : Monotone z) (a b : ℝ) : coordinateCount (Icc a b) z ≤
      2 * coordinateCount (Icc a b) (z ∘ evenRankEmbedding n) + 1 := by
  rw [coordinateCount_eq_evenRank_add_oddRank]
  have := coordinateCount_oddRank_le_evenRank_add_one z hz a b
  omega

end LevyProbe
