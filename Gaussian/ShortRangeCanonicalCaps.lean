module

public import Gaussian.ShortRangeIndexMaskBridges
import Mathlib.Analysis.SpecificLimits.Basic

/-! The manuscript cutoff keeps adjacent ranks and admits the usual decreasing cap sequence. -/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace LevyProbe

/-- The actual index cutoff excludes self-interactions and retains every adjacent pair. -/
theorem shortRangeIndexNeighbors_admissible {n : ℕ} (left right radius : ℕ) (hRadius : 1 ≤ radius) :
    (∀ i j : Fin (n+1), j ∈ shortRangeIndexNeighbors left right radius i ↔
      i ∈ shortRangeIndexNeighbors left right radius j) ∧
    (∀ i : Fin (n+1), i ∉ shortRangeIndexNeighbors left right radius i) ∧
    ∀ i : Fin n, i.succ ∈ shortRangeIndexNeighbors left right radius i.castSucc := by
  refine ⟨shortRangeIndexNeighbors_symmetric left right radius,?_,?_⟩
  · intro i hi
    exact ((mem_shortRangeIndexNeighbors left right radius i i).1 hi).1 rfl
  · intro i
    apply (mem_shortRangeIndexNeighbors left right radius i.castSucc i.succ).2
    have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
    refine ⟨hlt.ne,Or.inl ?_⟩
    have hVal : Nat.dist i.castSucc.val i.succ.val = 1 := by
      rw [Nat.dist_eq_sub_of_le hlt.le,Fin.val_castSucc,Fin.val_succ]
      omega
    rwa [hVal]

/-- One explicit decreasing positive sequence is enough for all nested cap selectors. -/
theorem exists_dysonCap_sequence : ∃ γ : ℕ → ℝ, (∀ k, 0 < γ k) ∧ StrictAnti γ ∧ Tendsto γ atTop (𝓝 0) := by
  let γ (k : ℕ) := 1/((k:ℝ)+1)
  refine ⟨γ,fun k => by dsimp [γ]; positivity,?_,tendsto_one_div_add_atTop_nhds_zero_nat⟩
  intro i j hij
  have hij' : (i:ℝ) < (j:ℝ) := by exact_mod_cast hij
  have hDen : (i:ℝ)+1 < (j:ℝ)+1 := by linarith only [hij']
  have h := inv_strictAnti₀ (show 0 < (i:ℝ)+1 by positivity) hDen
  simpa only [γ,one_div] using h

end LevyProbe
