module

public import Gaussian.MatrixBrownianNoncollisionStop
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-! Approximating the first violation of a closed condition by nested deterministic grids. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- `universalityperturbation2`: sampling an open violation on nested dense grids
recovers the first exit time, capped at `b`. The open violation may already hold at `a`. -/
theorem tendsto_dysonGridExit_of_isOpen {a b : ℝ} (hab : a ≤ b) {Bad : Set ℝ} (hBad : IsOpen Bad)
    (t : ℕ → ℕ → ℝ) (m : ℕ → ℕ) (ht : ∀ k, Monotone (t k))
    (hLeft : ∀ k, t k 0 = a) (hRight : ∀ k, t k (m k) = b)
    (hNested : ∀ k l, k ≤ l → ∀ j ≤ m k, ∃ i ≤ m l, t l i = t k j)
    (hDense : ∀ u ∈ Icc a b, ∀ δ > 0, ∃ k j, j ≤ m k ∧ dist (t k j) u < δ) :
    Tendsto (fun k => t k (dysonGridStopIndex (fun j => t k j ∉ Bad) (m k)))
      atTop (𝓝 (sInf ((Icc a b ∩ Bad) ∪ {b}))) := by
  let S := (Icc a b ∩ Bad) ∪ ({b} : Set ℝ)
  let τ := sInf S
  let F (k : ℕ) := t k (dysonGridStopIndex (fun j => t k j ∉ Bad) (m k))
  have hSb : b ∈ S := Or.inr rfl
  have hSBound : BddBelow S := by
    refine ⟨a, fun u hu => ?_⟩
    rcases hu with hu | hu
    · exact hu.1.1
    · simpa only [mem_singleton_iff.mp hu] using hab
  have hGrid (k j : ℕ) (hj : j ≤ m k) : t k j ∈ Icc a b := by
    refine ⟨?_, ?_⟩
    · rw [← hLeft k]
      exact ht k (Nat.zero_le j)
    · rw [← hRight k]
      exact ht k hj
  have hFmem (k : ℕ) : F k ∈ S := by
    let j := dysonGridStopIndex (fun j => t k j ∉ Bad) (m k)
    have hj := dysonGridStopIndex_le (fun j => t k j ∉ Bad) (m k)
    change t k j ∈ S
    rcases eq_or_lt_of_le hj with he | hl
    · rw [show j = m k from he, hRight k]
      exact hSb
    · exact Or.inl ⟨hGrid k j hj, not_not.mp (not_good_dysonGridStopIndex_of_lt hl)⟩
  have hFle {k j : ℕ} (hj : j ≤ m k) (hBadj : t k j ∈ Bad) : F k ≤ t k j := by
    apply ht k
    by_contra! h
    exact ((lt_dysonGridStopIndex_iff _ _ _).mp h).2 j le_rfl hBadj
  change Tendsto F atTop (𝓝 τ)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨u, hu, huε⟩ := exists_lt_of_csInf_lt ⟨b,hSb⟩ (lt_add_of_pos_right τ hε)
  have hout : ∀ᶠ k in atTop, F k < τ + ε := by
    rcases hu with hu | hu
    · have hOpen := Metric.mem_nhds_iff.mp (hBad.mem_nhds hu.2)
      obtain ⟨d, hd, hBall⟩ := hOpen
      let c := min d (τ+ε-u)
      have hc : 0 < c := lt_min hd (sub_pos.mpr huε)
      obtain ⟨k, j, hj, hDist⟩ := hDense u hu.1 c hc
      have hDist' : dist (t k j) u < d := hDist.trans_le (min_le_left ..)
      have hSample : t k j ∈ Bad := hBall (Metric.mem_ball.mpr hDist')
      have hUpper : t k j < τ + ε := by
        have h := hDist.trans_le (min_le_right d (τ+ε-u))
        rw [Real.dist_eq] at h
        linarith only [(abs_lt.mp h).2]
      filter_upwards [eventually_ge_atTop k] with l hl
      obtain ⟨i, hi, he⟩ := hNested k l hl j hj
      exact (hFle hi (he.symm ▸ hSample)).trans_lt (he.symm ▸ hUpper)
    · have hbε : b < τ + ε := (mem_singleton_iff.mp hu) ▸ huε
      exact Eventually.of_forall fun k => (ht k (dysonGridStopIndex_le _ _)).trans_lt (by simpa only [hRight k] using hbε)
  filter_upwards [hout] with k hk
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hSBound (hFmem k)))]
  linarith only [hk]

end LevyProbe
