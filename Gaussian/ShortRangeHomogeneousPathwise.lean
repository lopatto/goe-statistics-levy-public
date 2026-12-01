module

public import Gaussian.ShortRangeLocalKernelApplication
public import Gaussian.ShortRangeHomogeneousRankTail
public import Gaussian.ShortRangeMaskedVariation

/-! From the exact forced label equation to the homogeneous cutoff target. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix Interval

namespace LevyProbe

/-- For an ordered shortened path, the local homogeneous estimate follows
from two buffer tails and the central kernel entry estimate. This is the
pathwise part of LSY (3.203)–(3.207). -/
theorem ShortRangeKernelOn.abs_label_sub_homogeneousTarget
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {K ι : Type*}
    [TopologicalSpace K] [Fintype ι]
    (τ : C(K,Icc (0:ℝ) T)) (rank : ι → Fin n)
    (J : Fin n → Finset (Fin n)) (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j)
    (N : ℝ) {X D : DysonWindowPath n T} (hX : ∀ t, StrictMono (X t))
    {force : ℝ → Fin n → ℝ} (hContF : ContinuousOn force (Ioc 0 T))
    (hIntF : IntervalIntegrable force volume 0 T)
    (near core : Finset (Fin n)) (hSub : near ⊆ core)
    (Q : Matrix (Fin n) (Fin n) ℝ) {d : Fin n → ℝ}
    (hInit : D ⟨0,left_mem_Icc.2 hT⟩ = d)
    {small rough entry mid far bound : ℝ}
    (hSmall : 0 ≤ small) (hRough : 0 ≤ rough) (hFar : 0 ≤ far) (hBound : 0 ≤ bound)
    (hSmallVec : ∀ j ∈ core, |d j| ≤ small) (hRoughVec : ∀ j, |d j| ≤ rough)
    (hZero : ∀ u ∈ Ioc 0 T, ∀ j ∈ core, force u j = 0)
    (hForce : ∀ u ∈ Ioc 0 T, ∀ j ∉ core, |force u j| ≤ bound)
    {U : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ} :
    let R (t : ℝ) := shortRangeMaskedComparisonRate J N
      (extendDysonWindowPath hT X t) (extendDysonWindowPath hT X t)
    ShortRangeKernelOn R 0 T U →
    (∀ q r : ℝ, 0 < q → r ≤ T →
      ShortRangeForcedSolutionOn R force (extendDysonWindowPath hT D) (Icc q r)) →
    (∀ t i, ∀ j ∈ near, |U 0 (τ t).val (rank i) j-Q (rank i) j| ≤ entry) →
    (∀ t i, (∑ j ∈ core \ near, |U 0 (τ t).val (rank i) j|) ≤ mid) →
    (∀ t i, ∀ u ∈ Icc (0:ℝ) (τ t).val, (∑ j ∈ Finset.univ \ core, |U u (τ t).val (rank i) j|) ≤ far) →
    ∀ t i, |D (τ t) (rank i)-shortRangeHomogeneousTarget near Q rank d t i| ≤
      T*(far*bound)+((near.card:ℝ)*entry*small+mid*small+far*rough) := by
  intro R hU hODE hEntry hMid hTail t i
  have hContX := continuous_extendDysonWindowPath hT X
  have hInj (u : ℝ) : Function.Injective (extendDysonWindowPath hT X u) :=
    (hX (projIcc 0 T hT u)).injective
  have hRate : Continuous R := continuous_shortRangeMaskedComparisonRate J N hContX hContX hInj hInj
  have hR (i j : Fin n) : ContinuousOn (fun t => R t i j) (Icc 0 T) :=
    ((continuous_apply j).comp ((continuous_apply i).comp hRate)).continuousOn
  have hSym (t : ℝ) (_ : t ∈ Icc 0 T) (i j : Fin n) : R t i j = R t j i :=
    shortRangeMaskedComparisonRate_symm hJ N _ _ i j
  have hStart : extendDysonWindowPath hT D 0 = d := by
    rw [extendDysonWindowPath_of_mem hT D (left_mem_Icc.2 hT)]
    exact hInit
  have hPoint := hU.abs_forcedLabel_sub_local_kernel hR hSym
    (continuous_extendDysonWindowPath hT D).continuousOn hContF hIntF hODE (τ t).property
    (rank i) Q near core hSub hStart hSmall hRough hBound hSmallVec hRoughVec
    (hEntry t i) (hMid t i) (hTail t i) hZero hForce
  rw [extendDysonWindowPath_of_mem hT D (τ t).property] at hPoint
  exact hPoint.trans (add_le_add_left (mul_le_mul_of_nonneg_right (τ t).property.2 (mul_nonneg hFar hBound)) _)

/-- A uniform bound on the observed rows controls the time-constant
homogeneous target in the compact path norm. -/
theorem norm_shortRangeHomogeneousTarget_le {n : ℕ} {K ι : Type*}
    [TopologicalSpace K] [CompactSpace K] [Fintype ι] (near : Finset (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (rank : ι → Fin n) (d : Fin n → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hRow : ∀ i, (∑ j ∈ near, |Q (rank i) j|) ≤ R) :
    ‖shortRangeHomogeneousTarget (K:=K) near Q rank d‖ ≤ R*‖d‖ := by
  have hB := mul_nonneg hR (norm_nonneg d)
  apply (ContinuousMap.norm_le _ hB).2
  intro t
  apply (pi_norm_le_iff_of_nonneg hB).2
  intro i
  rw [Real.norm_eq_abs,shortRangeHomogeneousTarget_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ near, |Q (rank i) j| * ‖d‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm d j) (abs_nonneg _)
    _ ≤ R*‖d‖ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hRow i) (norm_nonneg _)

end LevyProbe
