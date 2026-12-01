module

public import Gaussian.ShortRangeFiniteVariationGrid
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Tactic.Linarith

/-! Continuous drift paths have uniform vanishing rectangle error along grid prefixes. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace LevyProbe

/-- The total absolute error of left rectangles for one real drift path. -/
def shortRangeRectangleError (f : ℝ → ℝ) (nodes : ℕ → ℝ) (steps : ℕ) : ℝ :=
  ∑ j ∈ Finset.range steps,
    |(∫ x in nodes j..nodes (j+1), f x)-f (nodes j)*(nodes (j+1)-nodes j)|

/-- The signed rectangle error at every prefix is controlled by the
same absolute error on the entire grid. -/
theorem abs_shortRangeRectanglePrefix_le (f : ℝ → ℝ) (nodes : ℕ → ℝ) {m n : ℕ}
    (hmn : m ≤ n) (hInt : ∀ j < n, IntervalIntegrable f volume (nodes j) (nodes (j+1))) :
    |(∑ j ∈ Finset.range m, f (nodes j)*(nodes (j+1)-nodes j))-(∫ x in nodes 0..nodes m, f x)| ≤
      shortRangeRectangleError f nodes n := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals (fun j hj => hInt j (hj.trans_le hmn)),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_sub_comm (f (nodes _) * _)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _ => abs_nonneg _

/-- Continuity on a compact time interval implies that the total
absolute left-rectangle error tends to zero for any vanishing mesh. -/
theorem tendsto_shortRangeRectangleError_zero {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (hCont : ContinuousOn f (Icc a b)) (nodes : ℕ → ℕ → ℝ) (steps : ℕ → ℕ)
    (hNodes : ∀ m, Monotone (nodes m)) (hLeft : ∀ m, nodes m 0 = a) (hRight : ∀ m, nodes m (steps m) = b)
    (hMesh : ∀ δ > 0, ∀ᶠ m in atTop, ∀ j < steps m, nodes m (j+1)-nodes m j < δ) :
    Tendsto (fun m => shortRangeRectangleError f (nodes m) (steps m)) atTop (𝓝 0) := by
  have hGrid (m j : ℕ) (hj : j ≤ steps m) : nodes m j ∈ Icc a b :=
    ⟨hLeft m ▸ hNodes m (Nat.zero_le j),hRight m ▸ hNodes m hj⟩
  have hCell (m j : ℕ) (hj : j < steps m) : Icc (nodes m j) (nodes m (j+1)) ⊆ Icc a b :=
    Icc_subset_Icc (hGrid m j hj.le).1 (hGrid m (j+1) hj).2
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let C := ε/(b-a+1)
  have hDen : 0 < b-a+1 := by linarith only [hab]
  have hC : 0 < C := div_pos hε hDen
  have hFinal : C*(b-a) < ε := by
    dsimp only [C]
    rw [div_mul_eq_mul_div,div_lt_iff₀ hDen]
    nlinarith only [hε]
  obtain ⟨δ,hδ,hOsc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hCont) C hC
  filter_upwards [hMesh δ hδ] with m hm
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)]
  calc
    _ ≤ ∑ j ∈ Finset.range (steps m), C*(nodes m (j+1)-nodes m j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have hs := hNodes m (Nat.le_succ j)
      apply abs_shortRange_integral_sub_left_le hs ((hCont.mono (hCell m j hj')).intervalIntegrable_of_Icc hs)
      intro x hx
      have hd : dist x (nodes m j) < δ := by
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
        exact (sub_le_sub_right hx.2 _).trans_lt (hm j hj')
      simpa only [Real.dist_eq] using (hOsc x (hCell m j hj' hx) (nodes m j) (hGrid m j hj'.le) hd).le
    _ = C*(b-a) := by rw [← Finset.mul_sum,Finset.sum_range_sub,hLeft m,hRight m]
    _ < ε := hFinal

end LevyProbe
