module

public import Gaussian.ShortRangeComparisonGridEdges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The original median rank keeps both rigid positions away from the finite flat grid edges. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- A nearby physical position has a fixed positive margin to both
finite flat-grid endpoints. This follows from the original median
rank and the physical density cap. -/
theorem shortRange_centered_flat_grid_position_margin
    {n : ℕ} (hn : 16 ≤ n) (center i : Fin n) (hCenter : center.val = (n-1)/2)
    (hNear : Nat.dist i.val center.val ≤ n/8) (origin x : ℝ) {mesh δ densityCap : ℝ}
    (hCap : 0 < densityCap) (hMesh : (densityCap*(n:ℝ))⁻¹ ≤ mesh) (hδ : δ ≤ 1/(64*densityCap))
    (hRigid : |x-flatParticleGrid origin mesh i| ≤ δ) :
    let R := 1/(64*densityCap)
    R < x-origin ∧ R < origin+(n:ℝ)*mesh-x := by
  intro R
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega : 0 < n)
  have hMesh₀ : 0 < mesh := (inv_pos.mpr (mul_pos hCap hn₀)).trans_le hMesh
  have hL : n/8+0 ≤ i.val := by unfold Nat.dist at hNear; omega
  have hU : i.val+0+n/8 ≤ n := by unfold Nat.dist at hNear; omega
  have hFloor : (n:ℝ)/16 ≤ ((n/8:ℕ):ℝ) := by
    have h := (show (n:ℝ) ≤ 8*((n/8:ℕ):ℝ)+7 by
      have h : n ≤ 8*(n/8)+7 := by omega
      exact_mod_cast h)
    have hMin : (16:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [h,hMin]
  have hProduct : 1/(16*densityCap) ≤ mesh*((n/8:ℕ):ℝ) := by
    calc
      _ = (densityCap*(n:ℝ))⁻¹*((n:ℝ)/16) := by field_simp [hCap.ne',hn₀.ne']
      _ ≤ _ := mul_le_mul hMesh hFloor (by positivity) hMesh₀.le
  have hWide : R+δ < mesh*((n/8:ℕ):ℝ) := by
    refine lt_of_lt_of_le ?_ hProduct
    have h : 0 < R := by unfold R; positivity
    change δ ≤ R at hδ
    have hEq : 1/(16*densityCap) = 4*R := by unfold R; field_simp [hCap.ne']; norm_num
    rw [hEq]
    linarith only [h,hδ]
  have hGrid := shortRange_flat_grid_physical_endpoint_margin i hL hU (origin := origin) hMesh₀.le hWide i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩)
  have hAbs := abs_le.mp hRigid
  exact ⟨by linarith only [hGrid.1,hAbs.1],by linarith only [hGrid.2,hAbs.2]⟩

end LevyProbe
