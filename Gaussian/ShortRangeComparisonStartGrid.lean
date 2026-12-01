module

public import Gaussian.ShortRangeGridObservation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lower-endpoint grids for a uniform comparison-energy remainder bound. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- A grid point below the observation is at most one mesh width away. -/
theorem exists_shortRangeGridLeftObservationIndex {a b mesh : ℝ} (hMeshNN : 0 ≤ mesh)
    (nodes : ℕ → ℝ) (steps : ℕ) (hLeft : nodes 0 = a) (hRight : nodes steps = b)
    (hMesh : ∀ j < steps, nodes (j+1)-nodes j ≤ mesh) (u : Icc a b) :
    ∃ j ≤ steps, nodes j ≤ u.val ∧ u.val-nodes j ≤ mesh := by
  classical
  have hExists : ∃ j, u.val ≤ nodes j := ⟨steps,hRight ▸ u.property.2⟩
  let j := Nat.find hExists
  have hj : j ≤ steps := Nat.find_min' hExists (hRight ▸ u.property.2)
  have huj : u.val ≤ nodes j := Nat.find_spec hExists
  cases hJ : j with
  | zero =>
    have hSame : u.val = nodes 0 := (hJ ▸ huj).antisymm (hLeft ▸ u.property.1)
    exact ⟨0,Nat.zero_le _,hSame.ge,by rw [hSame,sub_self]; exact hMeshNN⟩
  | succ k =>
    have hk : k < j := hJ ▸ Nat.lt_succ_self k
    have hPrev : nodes k < u.val := lt_of_not_ge (Nat.find_min hExists hk)
    have hku : k < steps := hk.trans_le hj
    exact ⟨k,hku.le,hPrev.le,(sub_le_sub_right (hJ ▸ huj) _).trans (hMesh k hku)⟩

/-- The left uniform grid covers every lower time using at most `m+1`
fixed section estimates, with a one-sided cover at mesh `(b-a)/m`. -/
theorem exists_shortRange_uniform_left_time_grid {a b : ℝ} (hab : a ≤ b) {m : ℕ} (hm : 0 < m) :
    ∃ grid : Finset ℝ, grid.card ≤ m+1 ∧ ↑grid ⊆ Icc a b ∧
      ∀ u ∈ Icc a b, ∃ q ∈ grid, q ≤ u ∧ u-q ≤ (b-a)/(m:ℝ) := by
  let delta := (b-a)/(m:ℝ)
  let node (j : ℕ) := a+(j:ℝ)*delta
  let grid := (Finset.range (m+1)).image node
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hDelta : 0 ≤ delta := div_nonneg (sub_nonneg.mpr hab) hmp.le
  have hLeft : node 0 = a := by simp [node]
  have hRight : node m = b := by unfold node delta; field_simp; ring
  have hStep (j : ℕ) (_ : j < m) : node (j+1)-node j ≤ delta := by
    unfold node
    rw [Nat.cast_add,Nat.cast_one]
    ring_nf
    exact le_rfl
  refine ⟨grid,Finset.card_image_le.trans_eq (Finset.card_range _),?_,?_⟩
  · intro q hq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    have hMono : Monotone node := fun _ _ hj => add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hDelta)
    exact ⟨hLeft ▸ hMono (Nat.zero_le j),hRight ▸ hMono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩
  · intro u hu
    obtain ⟨j,hj,hLow,hDist⟩ := exists_shortRangeGridLeftObservationIndex hDelta node m hLeft hRight hStep ⟨u,hu⟩
    exact ⟨node j,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩,hLow,hDist⟩

end LevyProbe
