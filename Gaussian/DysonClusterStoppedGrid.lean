module

public import Gaussian.ShortRangeStoppedGridTransition
public import Gaussian.DysonClusterRemainderGrid
import Mathlib.Tactic.Linarith

/-! Summing the lower expectation inequality for a bounded stopped collision barrier. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- A nonnegative drift and centered predictable term give a lower bound for
the final expectation of a stopped grid, up to the total absolute remainder. -/
theorem integral_dysonCluster_stoppedGrid_ge_of_residual {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (F J D e : ℕ → Ω → ℝ)
    (hF : ∀ j ≤ m, Integrable (F j) P)
    (hJ : ∀ j < m, Integrable (J j) P ∧ (∫ w, J j w ∂P) = 0)
    (hD : ∀ j < m, Integrable (D j) P ∧ 0 ≤ᵐ[P] D j)
    (he : ∀ j < m, Integrable (e j) P)
    (hStep : ∀ j < m, ∀ᵐ w ∂P, F (j+1) w-F j w = J j w+D j w+e j w) :
    (∫ w, F 0 w ∂P) - (∑ j ∈ Finset.range m, ∫ w, |e j w| ∂P) ≤ ∫ w, F m w ∂P := by
  let u (j : ℕ) := ∫ w, F j w ∂P
  let r (j : ℕ) := ∫ w, |e j w| ∂P
  have hCell (j : ℕ) (hj : j < m) : -r j ≤ u (j+1)-u j := by
    have hJI := (hJ j hj).1
    have hDI := (hD j hj).1
    have hSumI : Integrable (fun w => J j w+D j w) P := hJI.add hDI
    have hInt := integral_congr_ae (hStep j hj)
    rw [integral_sub (hF (j+1) hj) (hF j hj.le),integral_add hSumI (he j hj),
      integral_add hJI hDI,(hJ j hj).2,zero_add] at hInt
    have hDn := integral_nonneg_of_ae (hD j hj).2
    have heLo : -r j ≤ ∫ w, e j w ∂P := by
      rw [← integral_neg]
      exact integral_mono ((he j hj).abs.neg) (he j hj) fun w => neg_abs_le _
    change -r j ≤ (∫ w, F (j+1) w ∂P)-(∫ w, F j w ∂P)
    linarith only [hInt,hDn,heLo]
  have hSum := Finset.sum_le_sum (s := Finset.range m) fun j hj => hCell j (Finset.mem_range.mp hj)
  rw [Finset.sum_neg_distrib,Finset.sum_range_sub u m] at hSum
  change u 0-∑ j ∈ Finset.range m, r j ≤ u m
  linarith only [hSum]

/-- Stopping uses the whole safe left prefix, including the left endpoint of
the cell which enters a bad region. -/
theorem dysonCluster_stoppedGrid_sub_eq_indicator {Ω : Type*}
    (G : ℕ → Set Ω) (F : ℕ → Ω → ℝ) {m j : ℕ} (hj : j < m) (w : Ω) :
    let τ := dysonGridStopIndex (fun l => w ∈ G l) m
    let A := {w : Ω | ∀ l ≤ j, w ∈ G l}
    F (min (j+1) τ) w-F (min j τ) w = A.indicator (fun w => F (j+1) w-F j w) w := by
  classical
  intro τ A
  by_cases h : w ∈ A
  · have hjτ : j < τ := (lt_dysonGridStopIndex_iff _ _ _).mpr ⟨hj,h⟩
    rw [indicator_of_mem h,min_eq_left hjτ.le,min_eq_left (Nat.succ_le_of_lt hjτ)]
  · have hτ : τ ≤ j := le_of_not_gt fun hlt => h ((lt_dysonGridStopIndex_iff _ _ _).mp hlt).2
    rw [indicator_of_notMem h,min_eq_right hτ,min_eq_right (hτ.trans (Nat.le_succ _)),sub_self]

end LevyProbe
