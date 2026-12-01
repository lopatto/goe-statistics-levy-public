module

public import Comparison.UniformGrid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The vertical mesh starts at the fixed large height and reaches the height floor. -/

@[expose] public section

noncomputable section

open Set
open scoped Real

namespace LevyProbe

/-- Reverse the height grid while keeping a natural index for first failure. -/
def bulkMeshHeight (floor height : ℝ) (M k : ℕ) : ℝ :=
  height - (k : ℝ)*(height-floor)/M

theorem bulkMeshHeight_zero (floor height : ℝ) (M : ℕ) :
    bulkMeshHeight floor height M 0 = height := by simp [bulkMeshHeight]

/-- The downward and upward versions of the same linear grid agree. -/
theorem bulkMeshHeight_eq_intervalGridPoint {floor height : ℝ} {M : ℕ}
    (hM : 0 < M) (a : Fin (M+1)) :
    bulkMeshHeight floor height M (M-a.val) = intervalGridPoint floor height M a := by
  have ha : a.val ≤ M := Nat.le_of_lt_succ a.isLt
  have hM₀ : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  unfold bulkMeshHeight intervalGridPoint
  rw [Nat.cast_sub ha]
  field_simp
  ring

/-- Every retained height index lies in the prescribed closed corridor. -/
theorem bulkMeshHeight_mem_Icc {floor height : ℝ} {M k : ℕ}
    (h : floor ≤ height) (hM : 0 < M) (hk : k ≤ M) :
    bulkMeshHeight floor height M k ∈ Icc floor height := by
  have ha : M-k < M+1 := by omega
  let a : Fin (M+1) := ⟨M-k,ha⟩
  have he : M-a.val = k := by dsimp [a]; omega
  rw [← he, bulkMeshHeight_eq_intervalGridPoint hM]
  exact intervalGridPoint_mem_Icc h hM a

/-- The adjacent height difference is exactly the mesh spacing. -/
theorem bulkMeshHeight_succ (floor height : ℝ) (M k : ℕ) :
    bulkMeshHeight floor height M (k+1) =
      bulkMeshHeight floor height M k - (height-floor)/M := by
  unfold bulkMeshHeight
  push_cast
  ring

/-- Every height in the corridor has a retained index within one spacing. -/
theorem exists_bulkMeshHeight_dist_le {floor height y : ℝ} {M : ℕ}
    (hM : 0 < M) (hy : y ∈ Icc floor height) :
    ∃ k ≤ M, |y-bulkMeshHeight floor height M k| ≤ (height-floor)/M := by
  obtain ⟨a,ha⟩ := exists_intervalGridPoint_dist_le hy hM
  exact ⟨M-a.val, Nat.sub_le .., by simpa only [bulkMeshHeight_eq_intervalGridPoint hM] using ha⟩

/-- A fixed multiple of the fifth size power gives the paper's mesh step
uniformly on a fixed real interval or spectral corridor. -/
theorem bulk_mesh_step_le {length : ℝ} {L n : ℕ} (hL : 0 < L) (hn : 0 < n)
    (hlen : length ≤ L) :
    length / (↑(L*n^5) : ℝ) ≤ (n : ℝ)^(-5 : ℝ) := by
  have h : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL₀ : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  push_cast
  rw [div_mul_eq_div_div, Real.rpow_neg h.le, show (n : ℝ)^(5 : ℝ) = (n : ℝ)^(5 : ℕ) by
    exact Real.rpow_natCast _ 5, ← one_div]
  exact div_le_div_of_nonneg_right ((div_le_one hL₀).2 hlen) (by positivity)

end LevyProbe
