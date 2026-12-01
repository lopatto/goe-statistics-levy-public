module

public import Gaussian.MatrixBrownianDysonGrid

/-! First-exit stopping on a deterministic grid and its past-measurable weights. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- The first failed grid check, capped by the terminal index. -/
def dysonGridStopIndex (Good : ℕ → Prop) (m : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun r => ∀ j < r, Good j) m

theorem dysonGridStopIndex_le (Good : ℕ → Prop) (m : ℕ) : dysonGridStopIndex Good m ≤ m := by
  classical
  exact Nat.findGreatest_le m

private theorem dysonGridStopIndex_prefix (Good : ℕ → Prop) (m : ℕ) :
    ∀ j < dysonGridStopIndex Good m, Good j := by
  classical
  exact Nat.findGreatest_spec (P := fun r => ∀ j < r, Good j) (Nat.zero_le m)
    (fun j hj => (Nat.not_lt_zero j hj).elim)

theorem lt_dysonGridStopIndex_iff (Good : ℕ → Prop) (m j : ℕ) :
    j < dysonGridStopIndex Good m ↔ j < m ∧ ∀ k ≤ j, Good k := by
  classical
  constructor
  · intro h
    exact ⟨h.trans_le (dysonGridStopIndex_le _ _),
      fun k hk => dysonGridStopIndex_prefix _ _ _ (hk.trans_lt h)⟩
  · rintro ⟨hj, hGood⟩
    exact Nat.le_findGreatest (P := fun r => ∀ k < r, Good k) hj
      (fun k hk => hGood k (Nat.lt_succ_iff.mp hk))

/-- If the cap was not reached, the configuration at the stopped index is outside the safe set. -/
theorem not_good_dysonGridStopIndex_of_lt {Good : ℕ → Prop} {m : ℕ}
    (h : dysonGridStopIndex Good m < m) : ¬ Good (dysonGridStopIndex Good m) := by
  intro hg
  have h' : ∀ k ≤ dysonGridStopIndex Good m, Good k := by
    intro k hk
    rcases lt_or_eq_of_le hk with hc | rfl
    · exact dysonGridStopIndex_prefix _ _ _ hc
    · exact hg
  exact (Nat.lt_irrefl _)
    ((lt_dysonGridStopIndex_iff Good m _).2 ⟨h, h'⟩)

/-- The next increment is active precisely when all checks through its left endpoint pass. -/
def dysonGridActive (Good : ℕ → Prop) (j : ℕ) : ℝ := by
  classical
  exact if ∀ k ≤ j, Good k then 1 else 0

/-- A grid-stopped increment sum telescopes to the sampled first-exit value. -/
theorem sum_dysonGridStopped_sub (Good : ℕ → Prop) (f : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, dysonGridActive Good j * (f (j+1) - f j)) =
      f (dysonGridStopIndex Good m) - f 0 := by
  classical
  have hRange : (Finset.range m).filter (fun j => ∀ k ≤ j, Good k) =
      Finset.range (dysonGridStopIndex Good m) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, lt_dysonGridStopIndex_iff]
  simp_rw [dysonGridActive, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, hRange, Finset.sum_range_sub]

/-- The capped exit index of a measurable sampled process is itself measurable. -/
theorem measurable_dysonGridStopIndex {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {A : ℕ → Ω → X} (hA : ∀ j, Measurable (A j)) {K : Set X} (hK : MeasurableSet K)
    (m : ℕ) : Measurable (fun ω => dysonGridStopIndex (fun j => A j ω ∈ K) m) := by
  classical
  unfold dysonGridStopIndex
  apply measurable_findGreatest
  intro r hr
  have hEq : {ω | ∀ j < r, A j ω ∈ K} = ⋂ j : Fin r, (A j.val) ⁻¹' K := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    exact ⟨fun h j => h j.val j.isLt, fun h j hj => h ⟨j, hj⟩⟩
  rw [hEq]
  exact MeasurableSet.iInter fun j => (hA j.val) hK

/-- The decision to include the next increment depends measurably on the full past at its
left endpoint. -/
theorem measurableSet_matrixBrownianGridPrefix {n : ℕ} {K : Set (UpperEntries n)}
    (hK : MeasurableSet K) (t : ℕ → ℝ≥0) (ht : Monotone t) (j : ℕ) :
    MeasurableSet {p : MatrixBrownianPast n (t j) |
      ∀ k : Fin (j+1), realUpperEntries (p ⟨t k.val, ht (Nat.le_of_lt_succ k.isLt)⟩) ∈ K} := by
  have hEq : {p : MatrixBrownianPast n (t j) |
      ∀ k : Fin (j+1), realUpperEntries (p ⟨t k.val, ht (Nat.le_of_lt_succ k.isLt)⟩) ∈ K} =
      ⋂ k : Fin (j+1), (fun p : MatrixBrownianPast n (t j) =>
        realUpperEntries (p ⟨t k.val, ht (Nat.le_of_lt_succ k.isLt)⟩)) ⁻¹' K := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [hEq]
  exact MeasurableSet.iInter fun k =>
    ((measurable_realUpperEntries n).comp (measurable_pi_apply _)) hK

end LevyProbe
