module

public import Gaussian.ShortRangeComparisonReciprocalMask
public import Gaussian.TruncatedCauchyGridProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The interiors and exteriors of the smaller masked edge segments. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- Interior near edges stay within their label width plus twice the
flat-grid rigidity error. The same bound holds for every point between
the two particles. -/
theorem abs_sub_le_of_shortRangeIndexNearSegment_bulk {n left right radius : ℕ} {i j : Fin n}
    (hi : i.val ∈ Icc left right) (hMask : shortRangeIndexAdjacent left right radius i j)
    (z : Fin n → ℝ) (origin : ℝ) {mesh δ : ℝ} (hMesh : 0 ≤ mesh)
    (hI : |z i-flatParticleGrid origin mesh i| ≤ δ)
    (hJ : |z j-flatParticleGrid origin mesh j| ≤ δ) {u : ℝ} (hu : u ∈ uIcc (z i) (z j)) :
    |u-z i| ≤ (radius:ℝ)*mesh+2*δ := by
  have hDist : Nat.dist i.val j.val ≤ radius :=
    ((mem_shortRangeIndexNeighbors_of_bulk hi j).mp ((mem_shortRangeIndexNeighbors _ _ _ _ _).mpr hMask)).2
  apply (abs_sub_left_of_mem_uIcc hu).trans
  calc
    |z j-z i| ≤ |z j-flatParticleGrid origin mesh j|+
      (|flatParticleGrid origin mesh j-flatParticleGrid origin mesh i|+|flatParticleGrid origin mesh i-z i|) :=
      (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_le _ _ _))
    _ ≤ δ+((radius:ℝ)*mesh+δ) := by
      apply add_le_add hJ
      refine add_le_add ?_ (by rwa [abs_sub_comm])
      rw [abs_flatParticleGrid_sub origin mesh hMesh j i,Nat.dist_comm,mul_comm (radius:ℝ)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hDist) hMesh
    _ = _ := by linarith only

/-- For exterior rows all points on a near edge stay beyond the same
inner anchors, including the additional same-side exterior clique. -/
theorem le_abs_sub_of_shortRangeIndexNearSegment_exterior {n left right radius coreLeft coreRight : ℕ}
    {i j lo hi : Fin n} (hCoreLeft : left ≤ coreLeft) (hCoreRight : coreRight ≤ right)
    (hCore : coreLeft ≤ coreRight) (hLo : coreLeft+radius ≤ lo.val) (hHi : hi.val+radius ≤ coreRight)
    (hOut : i.val ∉ Icc coreLeft coreRight) (hMask : shortRangeIndexAdjacent left right radius i j)
    {z : Fin n → ℝ} (hOrder : Monotone z) {center gap : ℝ} (hAtLo : z lo ≤ center-gap)
    (hAtHi : center+gap ≤ z hi) {u : ℝ} (hu : u ∈ uIcc (z i) (z j)) : gap ≤ |u-center| := by
  by_cases hCase : i.val < coreLeft
  · have hI : i ≤ lo := by change i.val ≤ lo.val; omega
    have hJ : j ≤ lo := by
      change j.val ≤ lo.val
      rcases hMask.2 with h | h | h
      · rcases le_total i.val j.val with hd | hd
        · rw [Nat.dist_eq_sub_of_le hd] at h
          omega
        · omega
      · omega
      · omega
    have hU : u ≤ z lo := hu.2.trans (max_le (hOrder hI) (hOrder hJ))
    refine le_trans ?_ (neg_le_abs (u-center))
    linarith only [hU,hAtLo]
  · have hCase' : coreRight < i.val := lt_of_not_ge (fun h => hOut ⟨le_of_not_gt hCase,h⟩)
    have hI : hi ≤ i := by change hi.val ≤ i.val; omega
    have hJ : hi ≤ j := by
      change hi.val ≤ j.val
      rcases hMask.2 with h | h | h
      · rcases le_total i.val j.val with hd | hd
        · omega
        · rw [Nat.dist_eq_sub_of_le_right hd] at h
          omega
      · omega
      · omega
    have hU : z hi ≤ u := (le_min (hOrder hI) (hOrder hJ)).trans hu.1
    exact le_trans (by linarith only [hU,hAtHi] : gap ≤ u-center) (le_abs_self _)

end LevyProbe
