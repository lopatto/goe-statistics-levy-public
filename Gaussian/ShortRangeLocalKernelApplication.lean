module

public import Gaussian.ShortRangePositiveTimeForcingTail

/-! The three rank regions in the homogeneous application of the cutoff kernel. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix Interval

namespace LevyProbe

/-- The exact pointwise kernel error of LSY (3.203)–(3.207) splits into
entry errors in the local block, the intermediate row tail, and the exterior
row tail. Only the last term uses the full starting-vector envelope. -/
theorem abs_sub_mulVec_le_of_nested_rank_windows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U K : Matrix ι ι ℝ) (i : ι) (near core : Finset ι) (hSub : near ⊆ core) (d : ι → ℝ)
    {small rough entry intermediate far : ℝ} (hSmall : 0 ≤ small) (hRough : 0 ≤ rough)
    (hD : ∀ j ∈ core, |d j| ≤ small) (hAll : ∀ j, |d j| ≤ rough)
    (hEntry : ∀ j ∈ near, |U i j-K i j| ≤ entry)
    (hMid : (∑ j ∈ core \ near, |U i j|) ≤ intermediate)
    (hFar : (∑ j ∈ Finset.univ \ core, |U i j|) ≤ far) :
    |U.mulVec d i-(∑ j ∈ near, K i j*d j)| ≤
      (near.card:ℝ)*entry*small+intermediate*small+far*rough := by
  unfold Matrix.mulVec dotProduct
  let a (j : ι) := U i j*d j
  let b (j : ι) := K i j*d j
  let p := ∑ j ∈ near, (U i j-K i j)*d j
  let v := ∑ j ∈ core \ near, a j
  let w := ∑ j ∈ Finset.univ \ core, a j
  have hLocal : (∑ j ∈ near, a j)-(∑ j ∈ near, b j) = p := by
    unfold p a b
    simp_rw [sub_mul,Finset.sum_sub_distrib]
  have hOuter : w+(∑ j ∈ core, a j) = ∑ j, a j := Finset.sum_sdiff (Finset.subset_univ core)
  have hInner : v+(∑ j ∈ near, a j) = ∑ j ∈ core, a j := Finset.sum_sdiff hSub
  have hSplit : (∑ j, a j)-(∑ j ∈ near, b j) = p+v+w := by
    rw [← hOuter,← hInner,← hLocal]
    abel
  have hp : |p| ≤ (near.card:ℝ)*entry*small := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ near, entry*small := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        exact mul_le_mul (hEntry j hj) (hD j (hSub hj)) (abs_nonneg _) ((abs_nonneg _).trans (hEntry j hj))
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring
  have hv : |v| ≤ intermediate*small := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ core \ near, |U i j| * small := by
        apply Finset.sum_le_sum
        intro j hj
        rw [show a j = U i j*d j from rfl,abs_mul]
        exact mul_le_mul_of_nonneg_left (hD j (Finset.mem_sdiff.1 hj).1) (abs_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hMid hSmall
  have hw : |w| ≤ far*rough := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.univ \ core, |U i j| * rough := by
        apply Finset.sum_le_sum
        intro j _
        rw [show a j = U i j*d j from rfl,abs_mul]
        exact mul_le_mul_of_nonneg_left (hAll j) (abs_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hFar hRough
  change |(∑ j, a j)-(∑ j ∈ near, b j)| ≤ _
  rw [hSplit]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hp hv)) hw)

/-- The actual positive-time forced label equation and the three kernel row
bounds together give the local homogeneous comparison on each safe label. -/
theorem ShortRangeKernelOn.abs_forcedLabel_sub_local_kernel
    {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ℝ → ι → ι → ℝ} {T : ℝ}
    {U : ℝ → ℝ → Matrix ι ι ℝ} (hU : ShortRangeKernelOn R 0 T U)
    (hCont : ∀ i j, ContinuousOn (fun u => R u i j) (Icc 0 T))
    (hSym : ∀ u ∈ Icc 0 T, ∀ i j, R u i j = R u j i)
    {g force : ℝ → ι → ℝ} (hg : ContinuousOn g (Icc 0 T))
    (hContF : ContinuousOn force (Ioc 0 T)) (hIntF : IntervalIntegrable force volume 0 T)
    (hSol : ∀ s t : ℝ, 0 < s → t ≤ T → ShortRangeForcedSolutionOn R force g (Icc s t))
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : ι) (K : Matrix ι ι ℝ)
    (near core : Finset ι) (hSub : near ⊆ core) {d : ι → ℝ} (hInit : g 0 = d)
    {small rough entry intermediate far bound : ℝ}
    (hSmall : 0 ≤ small) (hRough : 0 ≤ rough) (hBound : 0 ≤ bound)
    (hD : ∀ j ∈ core, |d j| ≤ small) (hAll : ∀ j, |d j| ≤ rough)
    (hEntry : ∀ j ∈ near, |U 0 t i j-K i j| ≤ entry)
    (hMid : (∑ j ∈ core \ near, |U 0 t i j|) ≤ intermediate)
    (hFar : ∀ u ∈ Icc 0 t, (∑ j ∈ Finset.univ \ core, |U u t i j|) ≤ far)
    (hZero : ∀ u ∈ Ioc 0 T, ∀ j ∈ core, force u j = 0)
    (hForce : ∀ u ∈ Ioc 0 T, ∀ j ∉ core, |force u j| ≤ bound) :
    |g t i-(∑ j ∈ near, K i j*d j)| ≤
      t*(far*bound)+((near.card:ℝ)*entry*small+intermediate*small+far*rough) := by
  have hf := hU.abs_sub_evolution_le_of_positiveTime_forcing_tail hCont hSym hg hContF hIntF hSol
    ht i core hBound (fun u hu => hFar u (Ioc_subset_Icc_self hu)) hZero hForce
  rw [hInit] at hf
  have hTail := abs_sub_mulVec_le_of_nested_rank_windows (U 0 t) K i near core hSub d
    hSmall hRough hD hAll hEntry hMid (hFar 0 (left_mem_Icc.2 ht.1))
  exact (abs_sub_le _ _ _).trans (add_le_add hf hTail)

end LevyProbe
