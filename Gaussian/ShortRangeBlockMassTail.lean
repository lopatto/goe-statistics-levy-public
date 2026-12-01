module

public import Gaussian.TruncatedCauchyBlockColumnMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparing the lattice kernel block mass with the sampled continuum mass. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace LevyProbe

/-- `universalityperturbation2`: a reciprocal-square profile controls the
mass missed by a block containing a buffer around the source. This is
the lattice tail estimate in LSY v4 (3.170). -/
theorem sum_shortRangeIndexBlock_compl_le_of_invSq {n : ℕ} (values : Fin n → ℝ)
    (center source : Fin n) {radius margin : ℕ} (hMargin : 0 < margin)
    (hBuffer : Nat.dist center.val source.val + margin ≤ radius)
    {C : ℝ} (hC : 0 ≤ C) (hNonneg : ∀ i, 0 ≤ values i)
    (hDecay : ∀ i, margin < Nat.dist source.val i.val →
      values i ≤ C * ((Nat.dist source.val i.val : ℝ)^2)⁻¹) :
    (∑ i ∈ Finset.univ \ shortRangeIndexBlock center radius, values i) ≤ C * (2 / (margin : ℝ)) := by
  let outside := Finset.univ.filter (fun i : Fin n => margin < Nat.dist source.val i.val)
  calc
    _ ≤ ∑ i ∈ outside, values i := Finset.sum_le_sum_of_subset_of_nonneg
      (shortRangeIndexBlock_compl_subset_dist_gt center source hBuffer) (fun i _ _ => hNonneg i)
    _ ≤ ∑ i ∈ outside, C * ((Nat.dist source.val i.val : ℝ)^2)⁻¹ :=
      Finset.sum_le_sum fun i hi => hDecay i (Finset.mem_filter.mp hi).2
    _ ≤ C * (2 / (margin : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_inv_sq_dist_gt_le source hMargin) hC

/-- `universalityperturbation2`: when most input weights lie at well
buffered sources, near-source column normalization and a uniform bound
on the other columns compare the two block masses. The total masses of
the unsmoothed evolution and the smoothing input agree. -/
theorem abs_shortRangeBlock_mass_sub_smoothed_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (block near : Finset ι) (P : Matrix ι ι ℝ) (values weights : ι → ℝ)
    {scale nearError farError outside inputTail : ℝ} (hScale : 0 ≤ scale)
    (hNearError : 0 ≤ nearError) (hFarError : 0 ≤ farError)
    (hValue : ∀ i, 0 ≤ values i) (hWeights : ∀ j, 0 ≤ weights j)
    (hTotal : (∑ i, values i) = (∑ j, weights j))
    (hNear : ∀ j ∈ near, |(∑ i ∈ block, P i j) - 1| ≤ nearError)
    (hFar : ∀ j ∉ near, |(∑ i ∈ block, P i j) - 1| ≤ farError)
    (hOutside : scale * (∑ i ∈ Finset.univ \ block, values i) ≤ outside)
    (hInputTail : scale * (∑ j ∈ Finset.univ \ near, weights j) ≤ inputTail) :
    |scale * ((∑ i ∈ block, values i) - (∑ i ∈ block, P.mulVec weights i))| ≤
      outside + nearError * (scale * ∑ j, weights j) + farError * inputTail := by
  let error (j : ι) := if j ∈ near then nearError else farError
  have hColumn (j : ι) : |(∑ i ∈ block, P i j) - 1| ≤ error j := by
    by_cases hj : j ∈ near
    · simpa only [error, ite_eq_left hj] using hNear j hj
    · simpa only [error, ite_eq_right hj] using hFar j hj
  have hSmooth := abs_shortRangeBlock_mass_sub_weights_le block P weights error hWeights hColumn
  have hSplit : (∑ j, weights j * error j) =
      farError * (∑ j ∈ Finset.univ \ near, weights j) + nearError * ∑ j ∈ near, weights j := by
    rw [← Finset.sum_sdiff (Finset.subset_univ near), Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [error, ite_eq_right (Finset.mem_sdiff.mp hj).2, mul_comm]
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [error, ite_eq_left hj, mul_comm]
  have hNearMass : (∑ j ∈ near, weights j) ≤ ∑ j, weights j := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ near) (fun j _ _ => hWeights j)
  have hError : scale * (∑ j, weights j * error j) ≤
      nearError * (scale * ∑ j, weights j) + farError * inputTail := by
    rw [hSplit, mul_add]
    have hNear' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNearMass hScale) hNearError
    have hFar' := mul_le_mul_of_nonneg_left hInputTail hFarError
    nlinarith only [hNear', hFar']
  let V := ∑ i ∈ block, values i
  let W := ∑ j, weights j
  let F := ∑ i ∈ block, P.mulVec weights i
  have hL : |V - W| = ∑ i ∈ Finset.univ \ block, values i := by
    rw [show W = ∑ i, values i from hTotal.symm]
    exact abs_shortRangeBlock_mass_sub_total_eq block values hValue
  have hR : |W - F| ≤ ∑ j, weights j * error j := by
    rw [abs_sub_comm]
    exact hSmooth
  change |scale * (V-F)| ≤ _
  rw [abs_mul, abs_of_nonneg hScale]
  have hCompare := mul_le_mul_of_nonneg_left ((abs_sub_le V W F).trans (add_le_add (le_of_eq hL) hR)) hScale
  rw [mul_add] at hCompare
  linarith only [hCompare, hOutside, hError]

end LevyProbe
