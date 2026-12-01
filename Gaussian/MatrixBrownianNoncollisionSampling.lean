module

public import Gaussian.MatrixBrownianNoncollisionLocalization
public import Gaussian.MatrixBrownianNoncollisionStop

/-! Dense deterministic grids record any Vandermonde collision inside the norm stop. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped NNReal Topology

namespace LevyProbe

/-- A time inside a monotone grid interval is within the maximal mesh size of a sampled time. -/
theorem exists_grid_time_dist_le {t : ℕ → ℝ≥0} (ht : Monotone t) {m : ℕ}
    {u δ : ℝ≥0} (hu : t 0 ≤ u) (hm : u ≤ t m)
    (hMesh : ∀ j < m, t (j+1) - t j ≤ δ) :
    ∃ j ≤ m, dist (t j) u ≤ (δ : ℝ) := by
  let hExists : ∃ j, u ≤ t j := ⟨m, hm⟩
  let j := Nat.find hExists
  have hj : j ≤ m := Nat.find_min' hExists hm
  have hU : u ≤ t j := Nat.find_spec hExists
  refine ⟨j, hj, ?_⟩
  by_cases hj₀ : j = 0
  · have he : t j = u := le_antisymm (by simpa only [hj₀] using hu) hU
    rw [he, dist_self]
    exact δ.2
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj₀
  have hPred : t k < u := lt_of_not_ge (Nat.find_min hExists
    (show k < j by rw [hk]; exact Nat.lt_succ_self _))
  have hLe : k < m := lt_of_lt_of_le (by rw [hk]; exact Nat.lt_succ_self _) hj
  have hUreal : (u : ℝ) ≤ (t j : ℝ) := hU
  have hPredReal : (t k : ℝ) ≤ (u : ℝ) := hPred.le
  rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hUreal)]
  calc
    _ ≤ (t j : ℝ) - (t k : ℝ) := sub_le_sub_left hPredReal _
    _ = (↑(t (k+1) - t k : ℝ≥0) : ℝ) := by
      rw [hk, NNReal.coe_sub (ht (Nat.le_succ k))]
    _ ≤ (δ : ℝ) := hMesh k hLe

private theorem not_good_dysonGridStopIndex_of_exists {Good : ℕ → Prop} {m : ℕ}
    (hBad : ∃ j ≤ m, ¬ Good j) : ¬ Good (dysonGridStopIndex Good m) := by
  obtain ⟨j, hj, hBad⟩ := hBad
  rcases lt_or_eq_of_le (dysonGridStopIndex_le Good m) with h | h
  · exact not_good_dysonGridStopIndex_of_lt h
  · rw [h]
    by_cases hjm : j < m
    · have hlt : j < dysonGridStopIndex Good m := hjm.trans_eq h.symm
      exact (hBad (((lt_dysonGridStopIndex_iff Good m j).1 hlt).2 j le_rfl)).elim
    · have hj' : j = m := le_antisymm hj (Nat.le_of_not_gt hjm)
      simpa only [hj'] using hBad

/-- If the matrix path collides while its norm stays below the cap, every sufficiently fine
sampled grid exits at a Vandermonde below any fixed positive threshold. -/
theorem eventually_ascendingGOEVandermondeSq_gridStop_lt_of_collision {n : ℕ}
    {X : ℝ≥0 → UpperEntries n} (hX : Continuous X) {T : ℝ≥0} {R a : ℝ} (ha : 0 < a)
    (hNorm : ∀ u ≤ T, ‖X u‖ ≤ R)
    (hCollision : ∃ u ≤ T, ascendingGOEVandermondeSq (X u) = 0)
    (t : ℕ → ℕ → ℝ≥0) (m : ℕ → ℕ) (ht : ∀ k, Monotone (t k))
    (hStart : ∀ k, t k 0 = 0) (hEnd : ∀ k, t k (m k) = T)
    (hMesh : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ k in atTop,
      ∀ j < m k, t k (j+1) - t k j ≤ δ) :
    ∀ᶠ k in atTop,
      let Good (j : ℕ) := X (t k j) ∈ dysonLogSafeSet n R a
      ascendingGOEVandermondeSq (X (t k (dysonGridStopIndex Good (m k)))) < a := by
  obtain ⟨u, hu, hZero⟩ := hCollision
  have hOpen : IsOpen {v | ascendingGOEVandermondeSq (X v) < a} :=
    isOpen_lt ((continuous_ascendingGOEVandermondeSq n).comp hX) continuous_const
  have huOpen : u ∈ {v | ascendingGOEVandermondeSq (X v) < a} := by
    change ascendingGOEVandermondeSq (X u) < a
    rwa [hZero]
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.1 hOpen u huOpen
  let δ : ℝ≥0 := ⟨ε/2, (half_pos hε).le⟩
  filter_upwards [hMesh δ (half_pos hε)] with k hk
  intro Good
  have ht₀ : t k 0 ≤ u := by rw [hStart]; exact zero_le
  have htₘ : u ≤ t k (m k) := by rw [hEnd]; exact hu
  obtain ⟨j, hj, hjDist⟩ := exists_grid_time_dist_le (ht k) ht₀ htₘ hk
  have hjA : ascendingGOEVandermondeSq (X (t k j)) < a :=
    hBall (show dist (t k j) u < ε from hjDist.trans_lt (by change ε/2 < ε; linarith))
  have hjBad : ¬ Good j := fun hg => (not_le_of_gt hjA) hg.2
  have hBad := not_good_dysonGridStopIndex_of_exists (Good := Good) ⟨j, hj, hjBad⟩
  have hStopTime : t k (dysonGridStopIndex Good (m k)) ≤ T := by
    rw [← hEnd k]
    exact ht k (dysonGridStopIndex_le _ _)
  exact lt_of_not_ge fun h => hBad ⟨hNorm _ hStopTime, h⟩

end LevyProbe
