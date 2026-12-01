module

public import Gaussian.ShiftMesoscopicProfile
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-! Replacing the sampled shift by differences of cutoff primitives. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators NNReal

namespace LevyProbe

private theorem cutoffShiftPrimitive_sub_eq_intervalIntegral {χ p : ℝ → ℝ}
    (hχ : Continuous χ) (hp : Continuous p) (x a : ℝ) :
    cutoffShiftPrimitive χ p x-cutoffShiftPrimitive χ p a = ∫ u in a..x, χ u*p u := by
  have h := hχ.mul hp
  unfold cutoffShiftPrimitive
  exact intervalIntegral.integral_interval_sub_left (h.intervalIntegrable 0 x) (h.intervalIntegrable 0 a)

/-- The cutoff primitive has zero increment along a segment on which its
slope vanishes. This permits restricting the sum to the cutoff support. -/
theorem cutoffShiftPrimitive_sub_eq_zero_of_slope_eq_zero {χ p : ℝ → ℝ}
    (hχ : Continuous χ) (hp : Continuous p) {x a : ℝ}
    (hZero : ∀ u ∈ uIcc a x, χ u*p u = 0) :
    cutoffShiftPrimitive χ p x-cutoffShiftPrimitive χ p a = 0 := by
  rw [cutoffShiftPrimitive_sub_eq_intervalIntegral hχ hp]
  rw [intervalIntegral.integral_congr hZero, intervalIntegral.integral_zero]

/-- A sampled slope approximates a cutoff-primitive increment with an
error proportional to the displacement and the distance to its sampling point. -/
theorem abs_cutoffShiftPrimitive_sub_sampled_linear_le {χ p : ℝ → ℝ} {L : ℝ≥0}
    (hχ : Continuous χ) (hp : Continuous p) (hSlope : LipschitzWith L (fun u => χ u*p u))
    (x a r : ℝ) :
    |cutoffShiftPrimitive χ p x-cutoffShiftPrimitive χ p a-(χ r*p r)*(x-a)| ≤
      (L : ℝ)*(|a-r|+|x-a|)*|x-a| := by
  let g (u : ℝ) := χ u*p u
  have hg : Continuous g := hχ.mul hp
  have hEq : cutoffShiftPrimitive χ p x-cutoffShiftPrimitive χ p a-g r*(x-a) =
      ∫ u in a..x, (g u-g r) := by
    rw [cutoffShiftPrimitive_sub_eq_intervalIntegral hχ hp,
      intervalIntegral.integral_sub (hg.intervalIntegrable a x) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    change (∫ u in a..x, g u)-g r*(x-a) = _
    ring
  have hPoint (u : ℝ) (hu : u ∈ uIoc a x) : ‖g u-g r‖ ≤ (L : ℝ)*(|a-r|+|x-a|) := by
    have hLip := hSlope.dist_le_mul u r
    simp only [Real.dist_eq] at hLip
    have hDist : |u-r| ≤ |a-r|+|x-a| := calc
      _ = |(a-r)+(u-a)| := by congr 1; ring
      _ ≤ |a-r|+|u-a| := abs_add_le _ _
      _ ≤ _ := add_le_add_right (abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hu)) _
    rw [Real.norm_eq_abs]
    exact hLip.trans (mul_le_mul_of_nonneg_left hDist L.coe_nonneg)
  change |cutoffShiftPrimitive χ p x-cutoffShiftPrimitive χ p a-g r*(x-a)| ≤ _
  rw [hEq, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const hPoint

/-- `universalityperturbation2`: the finite sum in LSY v4 (7.11) differs
from the two mesoscopic primitive sums by the two slope-variation errors
and the mismatch of the deterministic reference positions. -/
theorem abs_sum_cutoffShiftPrimitive_diff_sub_sampledLinear_le {ι : Type*}
    (sites : Finset ι) {χ p : ℝ → ℝ} {L : ℝ≥0}
    (hχ : Continuous χ) (hp : Continuous p) (hSlope : LipschitzWith L (fun u => χ u*p u))
    (x y a b r : ι → ℝ) :
    |(∑ j ∈ sites, ((cutoffShiftPrimitive χ p (x j)-cutoffShiftPrimitive χ p (a j))-
        (cutoffShiftPrimitive χ p (y j)-cutoffShiftPrimitive χ p (b j))))-
      (∑ j ∈ sites, (χ (r j)*p (r j))*(x j-y j))| ≤
      ∑ j ∈ sites, ((L : ℝ)*(|a j-r j|+|x j-a j|)*|x j-a j| +
        (L : ℝ)*(|b j-r j|+|y j-b j|)*|y j-b j| + |χ (r j)*p (r j)| * |a j-b j|) := by
  let G := cutoffShiftPrimitive χ p
  let slope (j : ι) := χ (r j)*p (r j)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  let A := G (x j)-G (a j)-slope j*(x j-a j)
  let B := G (y j)-G (b j)-slope j*(y j-b j)
  let C := slope j*(a j-b j)
  change |(G (x j)-G (a j))-(G (y j)-G (b j))-slope j*(x j-y j)| ≤ _
  rw [show (G (x j)-G (a j))-(G (y j)-G (b j))-slope j*(x j-y j) = A-B-C by
    dsimp only [A, B, C]; ring]
  have hA := abs_cutoffShiftPrimitive_sub_sampled_linear_le hχ hp hSlope (x j) (a j) (r j)
  have hB := abs_cutoffShiftPrimitive_sub_sampled_linear_le hχ hp hSlope (y j) (b j) (r j)
  calc
    _ ≤ |A-B|+|C| := abs_sub _ _
    _ ≤ |A|+|B|+|C| := add_le_add_left (abs_sub _ _) _
    _ ≤ _ := by
      rw [show |C| = |slope j| * |a j-b j| from abs_mul _ _]
      exact add_le_add (add_le_add hA hB) le_rfl

end LevyProbe
