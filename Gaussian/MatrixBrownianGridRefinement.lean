module

public import Gaussian.MatrixBrownianRankGrid
import Gaussian.MatrixBrownianLinearRefinement
import TauCeti.Data.Finset.Sort
import TauCeti.Order.Interval.Set.Subdivision

/-! Common deterministic refinements for rank trace sums on different partitions. -/

@[expose] public section

noncomputable section

open Matrix Rigidity Set
open scoped BigOperators NNReal RealInnerProductSpace

namespace LevyProbe

/-- Inclusion of one finite time grid in a finer grid with the same endpoints. -/
structure MatrixBrownianGridRefinement (t r : ℕ → ℝ≥0) (m p : ℕ) where
  index : ℕ → ℕ
  bound : ∀ j ≤ m, index j ≤ p
  mono : MonotoneOn index (Iic m)
  first : index 0 = 0
  last : index m = p
  time_eq : ∀ j ≤ m, r (index j) = t j

/-- A pair of nondecreasing deterministic partitions of the same interval admits a common
nondecreasing refinement containing all their nodes. Duplicate nodes need no extra interval. -/
theorem exists_matrixBrownianGridRefinement (t u : ℕ → ℝ≥0) (ht : Monotone t) (hu : Monotone u)
    (m n : ℕ) (h₀ : t 0 = u 0) (h₁ : t m = u n) :
    ∃ (r : ℕ → ℝ≥0) (p : ℕ), Monotone r ∧
      Nonempty (MatrixBrownianGridRefinement t r m p) ∧
      Nonempty (MatrixBrownianGridRefinement u r n p) := by
  classical
  let d := (Finset.range (m+1)).image t ∪ (Finset.range (n+1)).image u
  have hd₀ : t 0 ∈ d := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))
  have hd₁ : t m ∈ d := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))
  have hd : d.Nonempty := ⟨t 0, hd₀⟩
  obtain ⟨r, hr, hstrict, _, himage, hfirst, hlast⟩ := d.exists_strictMonoOn_Iic_surj hd
  let p := d.card-1
  have hBounds (x : ℝ≥0) (hx : x ∈ d) : t 0 ≤ x ∧ x ≤ t m := by
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨ht (Nat.zero_le j), ht (Nat.le_of_lt_succ (Finset.mem_range.1 hj))⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨h₀.trans_le (hu (Nat.zero_le j)),
        (hu (Nat.le_of_lt_succ (Finset.mem_range.1 hj))).trans_eq h₁.symm⟩
  have hr₀ : r 0 = t 0 := by
    rw [hfirst]
    exact le_antisymm (Finset.min'_le _ _ hd₀) ((hBounds _ (Finset.min'_mem d hd)).1)
  have hr₁ : r p = t m := by
    change r (d.card-1) = t m
    rw [hlast]
    exact le_antisymm ((hBounds _ (Finset.max'_mem d hd)).2) (Finset.le_max' _ _ hd₁)
  have hBuild (v : ℕ → ℝ≥0) (hv : Monotone v) (l : ℕ)
      (hv₀ : v 0 = r 0) (hv₁ : v l = r p) (hmem : ∀ j ≤ l, v j ∈ d) :
      MatrixBrownianGridRefinement v r l p := by
    have hh (j : ℕ) (hj : j ≤ l) : ∃ q ≤ p, r q = v j := by
      have hm : v j ∈ r '' Iic (d.card-1) := by rw [himage]; exact hmem j hj
      exact hm
    let L (j : ℕ) : ℕ := if hj : j ≤ l then (hh j hj).choose else p
    have hL (j : ℕ) (hj : j ≤ l) : L j ≤ p ∧ r (L j) = v j := by
      simp only [L, dite_eq_left hj]
      exact (hh j hj).choose_spec
    refine ⟨L, fun j hj => (hL j hj).1, ?_, ?_, ?_, fun j hj => (hL j hj).2⟩
    · intro j hj k hk hjk
      apply (hstrict.le_iff_le (hL j hj).1 (hL k hk).1).1
      rw [(hL j hj).2, (hL k hk).2]
      exact hv hjk
    · apply hstrict.injOn (hL 0 (Nat.zero_le l)).1 (Nat.zero_le p)
      exact (hL 0 (Nat.zero_le l)).2.trans hv₀
    · apply hstrict.injOn (hL l le_rfl).1 (show p ≤ d.card - 1 from le_rfl)
      exact (hL l le_rfl).2.trans hv₁
  exact ⟨r, p, hr, ⟨hBuild t ht m hr₀.symm hr₁.symm fun j hj =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))⟩,
    ⟨hBuild u hu n (h₀.symm.trans hr₀.symm) (h₁.symm.trans hr₁.symm) fun j hj =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))⟩⟩

namespace MatrixBrownianGridRefinement

variable {t r : ℕ → ℝ≥0} {m p : ℕ} (E : MatrixBrownianGridRefinement t r m p)

/-- Every positive-width refined cell belongs to a coarse cell. -/
theorem exists_parent {k : ℕ} (hk : k < p) :
    ∃ j < m, E.index j ≤ k ∧ k < E.index (j+1) := by
  have h : k+1 ∈ Ioc (E.index 0) (E.index m) := by rw [E.first, E.last]; exact ⟨by omega, by omega⟩
  obtain ⟨j, hj, hj₀, hj₁⟩ := TauCeti.exists_lt_mem_Ioc_of_mem_Ioc h
  exact ⟨j, hj, Nat.le_of_lt_succ hj₀, Nat.lt_of_succ_le hj₁⟩

/-- The coarse interval containing the fine interval, or zero beyond the fine grid. -/
def parent (k : ℕ) : ℕ := if hk : k < p then (E.exists_parent hk).choose else 0

theorem parent_spec {k : ℕ} (hk : k < p) : E.parent k < m ∧
    E.index (E.parent k) ≤ k ∧ k < E.index (E.parent k + 1) := by
  unfold parent
  rw [dite_eq_left hk]
  exact (E.exists_parent hk).choose_spec

theorem parent_eq {j k : ℕ} (hj : j < m) (h₀ : E.index j ≤ k) (h₁ : k < E.index (j+1)) :
    E.parent k = j := by
  have hp := E.parent_spec (h₁.trans_le (E.bound _ (Nat.succ_le_of_lt hj)))
  refine le_antisymm (Nat.le_of_not_gt fun h => ?_) (Nat.le_of_not_gt fun h => ?_)
  · exact h₁.not_ge ((E.mono (Nat.succ_le_of_lt hj) hp.1.le h).trans hp.2.1)
  · exact hp.2.2.not_ge ((E.mono (Nat.succ_le_of_lt hp.1) hj.le h).trans h₀)

theorem time_parent_le (hr : Monotone r) (k : ℕ) : t (E.parent k) ≤ r k := by
  by_cases hk : k < p
  · have h := E.parent_spec hk
    rw [← E.time_eq _ h.1.le]
    exact hr h.2.1
  · simp only [parent, dite_eq_right hk]
    rw [← E.time_eq 0 (Nat.zero_le m), E.first]
    exact hr (Nat.zero_le _)

theorem time_le_parent_succ (hr : Monotone r) {k : ℕ} (hk : k < p) :
    r k ≤ t (E.parent k+1) := by
  have h := E.parent_spec hk
  rw [← E.time_eq _ (Nat.succ_le_of_lt h.1)]
  exact hr h.2.2.le

private theorem sum_Ico_index {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ l ≤ m, (∑ j ∈ Finset.range l, ∑ k ∈ Finset.Ico (E.index j) (E.index (j+1)), f k) =
      ∑ k ∈ Finset.Ico (E.index 0) (E.index l), f k := by
  intro l hl
  induction l with
  | zero => simp
  | succ l ih =>
    have h := ih (Nat.le_of_succ_le hl)
    rw [Finset.sum_range_succ, h]
    exact Finset.sum_Ico_consecutive f
      (E.mono (Nat.zero_le m) (Nat.le_of_succ_le hl) (Nat.zero_le l))
      (E.mono (Nat.le_of_succ_le hl) hl (Nat.le_succ l))

/-- The original rank sum equals the sum on the finer grid with each original rank test
frozen throughout the corresponding coarse interval. -/
theorem sum_rankIncrement_eq_refined {n : ℕ} {Ω : Type*}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (ht : Monotone t) (hr : Monotone r) (i : Fin n) (ω : Ω) :
    (∑ j ∈ Finset.range m, matrixBrownianRankIncrement B H₀ (t j) (t (j+1)) ω i) =
      ∑ k ∈ Finset.range p, matrixBrownianLinearIncrement B H₀ (r k) (r (k+1)-r k)
        (matrixBrownianRankTestAt (E.time_parent_le hr k) i) ω := by
  let Y (k : ℕ) := matrixBrownianLinearIncrement B H₀ (r k) (r (k+1)-r k)
    (matrixBrownianRankTestAt (E.time_parent_le hr k) i) ω
  have hSum := sum_Ico_index E Y m le_rfl
  have hRange : Finset.Ico 0 p = Finset.range p := by ext k; simp
  rw [E.first, E.last, hRange] at hSum
  change _ = ∑ k ∈ Finset.range p, Y k
  rw [← hSum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm := Finset.mem_range.1 hj
  let X (u : ℝ≥0) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
  let Q := ascendingGOERankTest i (realUpperEntries (X (t j)))
  let V (k : ℕ) := inner ℝ Q (Herm.ofPair (realUpperEntries (X (r k))))
  have hOne (k : ℕ) (hk : k ∈ Finset.Ico (E.index j) (E.index (j+1))) :
      Y k = V (k+1) - V k := by
    obtain ⟨h₀, h₁⟩ := Finset.mem_Ico.1 hk
    unfold Y matrixBrownianLinearIncrement matrixBrownianRankTestAt
    rw [add_tsub_cancel_of_le (hr (Nat.le_succ k))]
    change inner ℝ (ascendingGOERankTest i (realUpperEntries (X (t (E.parent k)))))
      (Herm.ofPair (realUpperEntries (X (r (k+1))-X (r k)))) = _
    rw [E.parent_eq hjm h₀ h₁]
    exact inner_realUpperEntries_sub Q _ _
  rw [Finset.sum_congr rfl hOne, Finset.sum_Ico_sub V (E.mono hjm.le (Nat.succ_le_of_lt hjm) (Nat.le_succ j))]
  unfold matrixBrownianRankIncrement matrixBrownianLinearIncrement matrixBrownianRankTestAt V
  rw [add_tsub_cancel_of_le (ht (Nat.le_succ j)), E.time_eq _ hjm.le, E.time_eq _ (Nat.succ_le_of_lt hjm)]
  exact inner_realUpperEntries_sub Q _ _

end MatrixBrownianGridRefinement

end LevyProbe
