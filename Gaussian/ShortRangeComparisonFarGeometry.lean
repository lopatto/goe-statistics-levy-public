module

public import Gaussian.ShortRangeComparisonSegmentGeometry
import Mathlib.Tactic.Linarith

/-! Source separation for exterior point, short-edge segment, and cutoff jumps. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- Monotonicity moves the same two far anchors to every point outside
the observed block. -/
theorem le_abs_sub_of_shortRangeComparisonExterior_point {n coreLeft coreRight : ℕ}
    {i lo hi : Fin n} (hLo : coreLeft ≤ lo.val) (hHi : hi.val ≤ coreRight) (hOut : i.val ∉ Icc coreLeft coreRight)
    {z : Fin n → ℝ} (hOrder : Monotone z) {center gap : ℝ} (hAtLo : z lo ≤ center - gap)
    (hAtHi : center + gap ≤ z hi) : gap ≤ |z i - center| := by
  by_cases hL : i.val < coreLeft
  · have hi : i ≤ lo := show i.val ≤ lo.val from hL.le.trans hLo
    have h := (hOrder hi).trans hAtLo
    exact (show gap ≤ -(z i - center) by linarith only [h]).trans (neg_le_abs _)
  · have hR : coreRight < i.val := lt_of_not_ge (fun h => hOut ⟨le_of_not_gt hL,h⟩)
    have hi : hi ≤ i := show hi.val ≤ i.val from hHi.trans hR.le
    have h := hAtHi.trans (hOrder hi)
    exact (show gap ≤ z i - center by linarith only [h]).trans (le_abs_self _)

/-- Every point used by the paired continuum generator remains outside
the tail boundary when the observed particle has one cutoff of slack. -/
theorem le_abs_sub_of_shortRangeComparisonCutoff_window {x y center gap cutoff : ℝ}
    (hFar : gap + cutoff ≤ |x - center|) (hy : y ∈ Icc (x - cutoff) (x + cutoff)) :
    gap ≤ |y - center| := by
  have hDist : |x - y| ≤ cutoff := abs_le.mpr ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  have hTriangle := abs_sub_le x y center
  linarith only [hFar,hDist,hTriangle]

end LevyProbe
