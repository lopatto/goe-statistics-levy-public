module

public import Gaussian.GOEDecimationVandermonde
public import Gaussian.GOEDecimationMoments
public import Gaussian.GOETupleProduct

/-! The ordered superposition chamber in even- and odd-rank coordinates. -/

@[expose] public section

noncomputable section

open Equiv MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

private theorem cutPredecessor_succ {n : ℕ} (j : Fin n) : cutPredecessor j.succ = j.castSucc := by
  apply Fin.ext
  simp [cutPredecessor]

/-- Membership in every odd interval gives the two inequalities adjacent to each even rank. -/
theorem forall_mem_decimationInterval_iff {n : ℕ} (y : Fin n → ℝ) (a : Fin (n + 1) → ℝ) :
    (∀ i, a i ∈ decimationInterval y i) ↔
      (∀ j : Fin n, a j.castSucc ≤ y j ∧ y j < a j.succ) := by
  constructor
  · intro h j
    have h₁ := (h j.castSucc).1
    have h₂ := (h j.succ).2
    exact ⟨by simpa [decimationPrefix, j.isLt] using h₁,
      by simpa [decimationPreviousPrefix, cutPredecessor_succ, decimationPrefix, j.isLt] using h₂⟩
  · intro h i
    constructor
    · by_cases hi : i.val < n
      · let j : Fin n := ⟨i.val, hi⟩
        have he : j.castSucc = i := Fin.ext rfl
        rw [← he]
        simpa [decimationPrefix, hi] using (h j).1
      · simp [decimationPrefix, hi]
    · by_cases hi : i.val = 0
      · simp [decimationPreviousPrefix, hi]
      · let j : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
        have he : j.succ = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
        rw [← he]
        simpa [decimationPreviousPrefix, cutPredecessor_succ, decimationPrefix, j.isLt] using (h j).2

private def evenPosition {n : ℕ} (i : Fin n) : Fin (n+(n+1)) :=
  Fin.cast (by omega : 2 * n + 1 = n + (n + 1)) (evenRankEmbedding n i)

private def oddPosition {n : ℕ} (i : Fin (n+1)) : Fin (n+(n+1)) :=
  Fin.cast (by omega : 2 * n + 1 = n + (n + 1)) (oddRankEmbedding n i)

private theorem oddPosition_lt_evenPosition {n : ℕ} (j : Fin n) : oddPosition j.castSucc < evenPosition j := by
  change 2 * j.val < 2 * j.val + 1
  omega

private theorem evenPosition_lt_oddPosition {n : ℕ} (j : Fin n) : evenPosition j < oddPosition j.succ := by
  change 2 * j.val + 1 < 2 * (j.val + 1)
  omega

private theorem strictMono_of_rank_interlacing {n : ℕ} {x : Fin (n+(n+1)) → ℝ}
    (h : ∀ j : Fin n, x (oddPosition j.castSucc) < x (evenPosition j) ∧
      x (evenPosition j) < x (oddPosition j.succ)) : StrictMono x := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have hlt : i.val < 2 * n := calc
    i.val < n + n := i.isLt
    _ = 2 * n := (two_mul n).symm
  let j : Fin n := ⟨i.val / 2, by omega⟩
  by_cases hi : i.val % 2 = 0
  · have he₁ : i.castSucc = oddPosition j.castSucc := by
      apply Fin.ext
      change i.val = 2 * (i.val / 2)
      omega
    have he₂ : i.succ = evenPosition j := by
      apply Fin.ext
      change i.val + 1 = 2 * (i.val / 2) + 1
      omega
    rw [he₁, he₂]
    exact (h j).1
  · have he₁ : i.castSucc = evenPosition j := by
      apply Fin.ext
      change i.val = 2 * (i.val / 2) + 1
      omega
    have he₂ : i.succ = oddPosition j.succ := by
      apply Fin.ext
      change i.val + 1 = 2 * (i.val / 2 + 1)
      omega
    rw [he₁, he₂]
    exact (h j).2

/-- Away from collisions, strict ordering is equivalent to the interlacing interval conditions
in even- and odd-rank coordinates. -/
theorem strictMono_iff_rank_interlacing {n : ℕ} {x : Fin (n+(n+1)) → ℝ} (hx : Function.Injective x) :
    StrictMono x ↔ StrictMono (evenRankSubtuple x) ∧
      ∀ i : Fin (n + 1), oddRankSubtuple x i ∈ decimationInterval (evenRankSubtuple x) i := by
  rw [forall_mem_decimationInterval_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · apply h.comp
      intro i j hij
      change 2 * i.val + 1 < 2 * j.val + 1
      have hij' : i.val < j.val := hij
      omega
    · intro j
      exact ⟨(h (oddPosition_lt_evenPosition j)).le, h (evenPosition_lt_oddPosition j)⟩
  · intro h
    apply strictMono_of_rank_interlacing
    intro j
    have hj := h.2 j
    exact ⟨lt_of_le_of_ne hj.1 (fun hEq =>
      (oddPosition_lt_evenPosition j).ne (hx hEq)), hj.2⟩

/-- The even and odd positions as one coordinate equivalence. -/
def rankParityIndexEquiv (n : ℕ) : Fin n ⊕ Fin (n+1) ≃ Fin (n+(n+1)) :=
  (rankParityEquiv n).trans (finCongr (by omega : 2 * n + 1 = n + (n+1)))

/-- Merging finite even- and odd-rank tuples. -/
def rankParityMerge (n : ℕ) : ((Fin n → ℝ) × (Fin (n+1) → ℝ)) ≃ᵐ (Fin (n+(n+1)) → ℝ) :=
  tupleMergeEquiv (rankParityIndexEquiv n)

/-- The rank-parity coordinate change preserves product volume. -/
theorem measurePreserving_rankParityMerge (n : ℕ) :
    MeasurePreserving (rankParityMerge n)
      ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (Fin (n+1) → ℝ))) volume :=
  measurePreserving_tupleMergeEquiv _

/-- In rank-parity coordinates the even-rank subtuple is the first component. -/
theorem evenRankSubtuple_rankParityMerge {n : ℕ} (p : (Fin n → ℝ) × (Fin (n+1) → ℝ)) :
    evenRankSubtuple (rankParityMerge n p) = p.1 := by
  funext i
  exact tupleMergeEquiv_apply_inl (rankParityIndexEquiv n) p i

/-- In rank-parity coordinates the odd-rank subtuple is the second component. -/
theorem oddRankSubtuple_rankParityMerge {n : ℕ} (p : (Fin n → ℝ) × (Fin (n+1) → ℝ)) :
    oddRankSubtuple (rankParityMerge n p) = p.2 := by
  funext i
  exact tupleMergeEquiv_apply_inr (rankParityIndexEquiv n) p i

/-- A coordinatewise product splits between the two rank-parity blocks. -/
theorem prod_rankParity {K : Type*} [CommMonoid K] {n : ℕ} (f : ℝ → K) (x : Fin (n+(n+1)) → ℝ) :
    (∏ i, f (x i)) = (∏ i, f (evenRankSubtuple x i)) * (∏ j, f (oddRankSubtuple x j)) := by
  rw [← Equiv.prod_comp (rankParityIndexEquiv n) (fun i => f (x i)), Fintype.prod_sum_type]
  rfl

end LevyProbe
