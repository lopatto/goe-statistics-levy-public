module

public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith

/-! Every observation time is approached by nodes of the common grid. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace LevyProbe

/-- The first node above an observation time is within one mesh width. -/
theorem exists_shortRangeGridObservationIndex {a b mesh : ℝ} (hMeshNN : 0 ≤ mesh)
    (nodes : ℕ → ℝ) (steps : ℕ) (hLeft : nodes 0 = a) (hRight : nodes steps = b)
    (hMesh : ∀ j < steps, nodes (j+1)-nodes j ≤ mesh) (u : Icc a b) :
    ∃ j ≤ steps, |nodes j-u.val| ≤ mesh := by
  classical
  have hExists : ∃ j, u.val ≤ nodes j := ⟨steps,hRight ▸ u.property.2⟩
  let j := Nat.find hExists
  have hj : j ≤ steps := Nat.find_min' hExists (hRight ▸ u.property.2)
  have huj : u.val ≤ nodes j := Nat.find_spec hExists
  refine ⟨j,hj,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr huj)]
  cases hJ : j with
  | zero =>
    rw [hLeft]
    exact (sub_nonpos.mpr u.property.1).trans hMeshNN
  | succ k =>
    have hk : k < j := hJ ▸ Nat.lt_succ_self k
    have hPrev : nodes k < u.val := lt_of_not_ge (Nat.find_min hExists hk)
    have hku : k < steps := hk.trans_le hj
    exact (sub_le_sub_left hPrev.le _).trans (hMesh k hku)

/-- A vanishing family of common grids admits deterministic nearby observation
indices whose actual node times tend to every time of the interval. -/
theorem exists_shortRangeGridObservationIndices {a b : ℝ}
    (nodes : ℕ → ℕ → ℝ) (steps : ℕ → ℕ) (hLeft : ∀ m, nodes m 0 = a)
    (hRight : ∀ m, nodes m (steps m) = b) (mesh : ℕ → ℝ) (hMeshNN : ∀ m, 0 ≤ mesh m)
    (hMesh : ∀ m j, j < steps m → nodes m (j+1)-nodes m j ≤ mesh m)
    (hMeshZero : Tendsto mesh atTop (𝓝 0)) :
    ∃ index : ℕ → Icc a b → ℕ, (∀ m u, index m u ≤ steps m) ∧
      ∀ u : Icc a b, Tendsto (fun m => nodes m (index m u)) atTop (𝓝 u.val) := by
  choose index hIndex hDistance using fun m u => exists_shortRangeGridObservationIndex
    (hMeshNN m) (nodes m) (steps m) (hLeft m) (hRight m) (hMesh m) u
  refine ⟨index,hIndex,fun u => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  filter_upwards [hMeshZero.eventually_lt_const hε] with m hm
  exact (hDistance m u).trans_lt hm

end LevyProbe
