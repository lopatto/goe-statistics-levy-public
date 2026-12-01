module

public import Gaussian.DysonLogCoefficients
public import Gaussian.MatrixBrownianNoncollisionRemainder

/-! Bounded predictable coefficients for the stopped real Dyson log expansion. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- The sampled safe-prefix decision written as a function of the complete past. -/
def matrixBrownianDysonLogPrefixWeight {n : ℕ} (K : Set (UpperEntries n))
    (t : ℕ → ℝ≥0) (ht : Monotone t) (j : ℕ) (p : MatrixBrownianPast n (t j)) : ℝ := by
  classical
  exact if ∀ k : Fin (j+1), realUpperEntries (p ⟨t k.val, ht (Nat.le_of_lt_succ k.isLt)⟩) ∈ K
    then 1 else 0

theorem measurable_matrixBrownianDysonLogPrefixWeight {n : ℕ} {K : Set (UpperEntries n)}
    (hK : MeasurableSet K) (t : ℕ → ℝ≥0) (ht : Monotone t) (j : ℕ) :
    Measurable (matrixBrownianDysonLogPrefixWeight K t ht j) := by
  classical
  unfold matrixBrownianDysonLogPrefixWeight
  exact Measurable.ite (measurableSet_matrixBrownianGridPrefix hK t ht j) measurable_const measurable_const

theorem matrixBrownianDysonLogPrefixWeight_eq_active {n : ℕ} {K : Set (UpperEntries n)}
    (t : ℕ → ℝ≥0) (ht : Monotone t) (j : ℕ) (p : ℝ≥0 → Matrix (Fin n) (Fin n) ℂ) :
    matrixBrownianDysonLogPrefixWeight K t ht j (fun u => p u) =
      dysonGridActive (fun k => realUpperEntries (p (t k)) ∈ K) j := by
  classical
  unfold matrixBrownianDysonLogPrefixWeight dysonGridActive
  have he : (∀ k : Fin (j+1), realUpperEntries (p (t k.val)) ∈ K) ↔
      ∀ k ≤ j, realUpperEntries (p (t k)) ∈ K :=
    ⟨fun h k hk => h ⟨k, Nat.lt_succ_of_le hk⟩, fun h k => h _ (Nat.le_of_lt_succ k.isLt)⟩
  by_cases h : ∀ k ≤ j, realUpperEntries (p (t k)) ∈ K
  · rw [ite_eq_left (he.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt he.mp h), ite_eq_right h]

theorem abs_matrixBrownianDysonLogPrefixWeight_le {n : ℕ} (K : Set (UpperEntries n))
    (t : ℕ → ℝ≥0) (ht : Monotone t) (j : ℕ) (p : MatrixBrownianPast n (t j)) :
    |matrixBrownianDysonLogPrefixWeight K t ht j p| ≤ 1 := by
  unfold matrixBrownianDysonLogPrefixWeight
  split_ifs <;> norm_num

theorem matrixBrownianPastUpper_mem_of_dysonLogPrefixWeight_ne_zero {n : ℕ}
    {K : Set (UpperEntries n)} {t : ℕ → ℝ≥0} {ht : Monotone t} {j : ℕ}
    {p : MatrixBrownianPast n (t j)} (h : matrixBrownianDysonLogPrefixWeight K t ht j p ≠ 0) :
    matrixBrownianPastUpper p ∈ K := by
  unfold matrixBrownianDysonLogPrefixWeight at h
  split_ifs at h with ha
  · exact ha ⟨j, Nat.lt_succ_self j⟩
  · exact (h rfl).elim

/-- The reciprocal-gap row used by the first derivative of the logarithmic observable. -/
def dysonLogGapRow {n : ℕ} (d : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ l ∈ Finset.univ.erase i, (d i - d l)⁻¹

theorem measurable_dysonLogGapRow {n : ℕ} {X : Type*} [MeasurableSpace X]
    {d : X → Fin n → ℝ} (hd : Measurable d) (i : Fin n) :
    Measurable (fun p => dysonLogGapRow (d p) i) := by
  unfold dysonLogGapRow
  exact Finset.measurable_sum _ fun j _ =>
    (((measurable_pi_apply i).comp hd).sub ((measurable_pi_apply j).comp hd)).inv

theorem abs_dysonLogGapRow_le {n : ℕ} {d : Fin n → ℝ} {g : ℝ} (hg : 0 < g)
    (hGap : ∀ i j, i ≠ j → g ≤ |d i - d j|) (i : Fin n) :
    |dysonLogGapRow d i| ≤ (n : ℝ) * g⁻¹ := by
  unfold dysonLogGapRow
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, |(d i - d j)⁻¹| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase i, g⁻¹ := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [abs_inv]
      exact inv_anti₀ hg (hGap i j (Finset.ne_of_mem_erase hj).symm)
    _ ≤ ∑ _j : Fin n, g⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) fun j _ _ => inv_nonneg.mpr hg.le
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

end LevyProbe
