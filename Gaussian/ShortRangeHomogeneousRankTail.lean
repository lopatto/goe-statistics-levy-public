module

public import Gaussian.ShortRangeDistanceTail
public import Gaussian.ShortRangeRankTimeProjection
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-! The initial displacement and inverse-square rank tail in the homogeneous comparison. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace LevyProbe

/-- The intermediate part of a kernel row costs at most two reciprocal
rank radii once the smaller observation window is inside the input cutoff. -/
theorem sum_abs_shortRangeKernel_le_of_rank_tail {n : ℕ}
    {center i : Fin n} {observed outer radius : ℕ}
    (hRadius : 0 < radius) (hi : Nat.dist center.val i.val ≤ observed)
    (hBuffer : observed+radius ≤ outer) (s : Finset (Fin n))
    (hOutside : ∀ j ∈ s, outer < Nat.dist center.val j.val)
    (U : Matrix (Fin n) (Fin n) ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hEntry : ∀ j ∈ s, |U i j| ≤ A*((Nat.dist i.val j.val : ℝ)^2)⁻¹) :
    (∑ j ∈ s, |U i j|) ≤ 2*A/(radius:ℝ) := by
  let tail := Finset.univ.filter (fun j : Fin n => radius < Nat.dist i.val j.val)
  have hs : s ⊆ tail := by
    intro j hj
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩
    have h := Nat.dist.triangle_inequality center.val i.val j.val
    have hOut := hOutside j hj
    omega
  calc
    _ ≤ ∑ j ∈ s, A*((Nat.dist i.val j.val : ℝ)^2)⁻¹ := by
      apply Finset.sum_le_sum
      exact hEntry
    _ = A*(∑ j ∈ s, ((Nat.dist i.val j.val : ℝ)^2)⁻¹) := (Finset.mul_sum ..).symm
    _ ≤ A*(∑ j ∈ tail, ((Nat.dist i.val j.val : ℝ)^2)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)) hA
    _ ≤ A*(2/(radius:ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_dist_gt_le i hRadius) hA
    _ = _ := by ring

/-- The deterministic homogeneous matrix is applied to the truncated initial displacement.
The resulting vector is observed as a constant function of the final time. -/
def shortRangeHomogeneousTarget {n : ℕ} {K ι : Type*}
    [TopologicalSpace K] [Fintype ι] (near : Finset (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (rank : ι → Fin n) (d : Fin n → ℝ) :
    C(K,ι → ℝ) :=
  ContinuousMap.const K (fun i => ∑ j ∈ near, Q (rank i) j*d j)

@[simp] theorem shortRangeHomogeneousTarget_apply {n : ℕ} {K ι : Type*}
    [TopologicalSpace K] [Fintype ι] (near : Finset (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (rank : ι → Fin n) (d : Fin n → ℝ) (t : K) (i : ι) :
    shortRangeHomogeneousTarget near Q rank d t i = ∑ j ∈ near, Q (rank i) j*d j := rfl

/-- The homogeneous target is continuous in the whole starting displacement vector. -/
theorem continuous_shortRangeHomogeneousTarget {n : ℕ} {K ι : Type*}
    [TopologicalSpace K] [CompactSpace K] [Fintype ι] (near : Finset (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (rank : ι → Fin n) :
    Continuous (shortRangeHomogeneousTarget (K:=K) near Q rank) := by
  have h : Continuous (fun d : Fin n → ℝ => fun i : ι => ∑ j ∈ near, Q (rank i) j*d j) := by
    apply continuous_pi
    intro i
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
  exact ContinuousMap.continuous_const'.comp h

end LevyProbe
