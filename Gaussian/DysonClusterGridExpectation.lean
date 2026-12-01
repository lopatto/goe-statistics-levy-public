module

public import Gaussian.DysonClusterStoppedGrid
import Mathlib.Tactic.Linarith

/-! The safe-prefix expectation inequality telescopes exactly to the stopped index. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- Measurability of the active grid set through a specified left endpoint. -/
theorem measurableSet_dysonCluster_grid_active {Ω : Type*} [MeasurableSpace Ω]
    (G : ℕ → Set Ω) {j : ℕ} (hG : ∀ l ≤ j, MeasurableSet (G l)) :
    MeasurableSet {w | ∀ l ≤ j, w ∈ G l} := by
  have he : {w | ∀ l ≤ j, w ∈ G l} = ⋂ l : Fin (j+1), G l.val := by
    ext w
    simp only [mem_ofPred_eq,mem_iInter]
    exact ⟨fun h l => h l.val (Nat.le_of_lt_succ l.isLt),
      fun h l hl => h ⟨l,Nat.lt_succ_of_le hl⟩⟩
  rw [he]
  exact MeasurableSet.iInter fun l => hG l.val (Nat.le_of_lt_succ l.isLt)

/-- A lower expected bound for each active increment gives the corresponding
bound for the whole grid stopped at its first unsafe index. -/
theorem integral_dysonCluster_gridStop_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (m : ℕ) (G : ℕ → Set Ω)
    (hG : ∀ j, MeasurableSet (G j)) (F : ℕ → Ω → ℝ) (hF : ∀ j, Measurable (F j))
    {M : ℝ} (hB : ∀ j w, |F j w| ≤ M) (e : ℕ → ℝ)
    (hStep : ∀ j < m, -e j ≤ ∫ w, ({w | ∀ l ≤ j, w ∈ G l}:Set Ω).indicator
      (fun w => F (j+1) w-F j w) w ∂P) :
    (∫ w, F 0 w ∂P)-(∑ j ∈ Finset.range m, e j) ≤
      ∫ w, F (dysonGridStopIndex (fun j => w ∈ G j) m) w ∂P := by
  let τ (w : Ω) := dysonGridStopIndex (fun j => w ∈ G j) m
  let S (j : ℕ) (w : Ω) := F (min j (τ w)) w
  let E (j : ℕ) := ∫ w, S j w ∂P
  have hSM (j : ℕ) : Measurable (S j) := measurable_dysonGridStoppedValue G hG m j F hF
  have hSI (j : ℕ) : Integrable (S j) P := Integrable.of_bound (hSM j).aestronglyMeasurable M
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hB _ w)
  have hCell (j : ℕ) (hj : j < m) : -e j ≤ E (j+1)-E j := by
    have hEq : (fun w => S (j+1) w-S j w) =
        ({w | ∀ l ≤ j, w ∈ G l}:Set Ω).indicator (fun w => F (j+1) w-F j w) := by
      funext w
      exact dysonCluster_stoppedGrid_sub_eq_indicator G F hj w
    have h := hStep j hj
    rw [← hEq,integral_sub (hSI (j+1)) (hSI j)] at h
    exact h
  have hSum := Finset.sum_le_sum (s := Finset.range m) fun j hj => hCell j (Finset.mem_range.mp hj)
  rw [Finset.sum_neg_distrib,Finset.sum_range_sub E m] at hSum
  have h₀ : E 0 = ∫ w, F 0 w ∂P := by simp [E,S]
  have hm : E m = ∫ w, F (τ w) w ∂P := by
    apply integral_congr_ae
    exact ae_of_all _ fun w => by
      change F (min m (τ w)) w = F (τ w) w
      rw [min_eq_right (dysonGridStopIndex_le _ _)]
  rw [h₀,hm] at hSum
  change _ ≤ ∫ w, F (τ w) w ∂P
  linarith only [hSum]

end LevyProbe
