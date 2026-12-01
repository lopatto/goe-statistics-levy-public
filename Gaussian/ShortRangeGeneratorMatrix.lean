module

public import Gaussian.ShortRangeKernel
public import Gaussian.ShortRangeDistanceTail

/-! Matrix form and absolute row mass of the finite short-range generator. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `universalityperturbation2`: the finite generator written as a
matrix, with the negative jump mass on the diagonal. -/
def shortRangeGeneratorMatrix (rate : ι → ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => rate i j - if i = j then ∑ k, rate i k else 0

theorem shortRangeGeneratorMatrix_apply_of_ne (rate : ι → ι → ℝ) {i j : ι} (hij : i ≠ j) :
    shortRangeGeneratorMatrix rate i j = rate i j := by
  simp [shortRangeGeneratorMatrix, hij]

theorem shortRangeGeneratorMatrix_diag (rate : ι → ι → ℝ) (i : ι) :
    shortRangeGeneratorMatrix rate i i = -(∑ j ∈ Finset.univ.erase i, rate i j) := by
  simp only [shortRangeGeneratorMatrix, eq_self, ite_true]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  ring

theorem shortRangeGeneratorMatrix_mulVec (rate : ι → ι → ℝ) (v : ι → ℝ) :
    (shortRangeGeneratorMatrix rate).mulVec v = shortRangeGenerator rate v := by
  funext i
  have hDiagonal : (∑ j, (if i = j then ∑ k, rate i k else 0) * v j) =
      (∑ k, rate i k) * v i := by
    calc
      _ = ∑ j, if j = i then (∑ k, rate i k) * v i else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j = i
        · subst j
          simp
        · simp [hj, Ne.symm hj]
      _ = _ := by simp
  change (∑ j, (rate i j - if i = j then ∑ k, rate i k else 0) * v j) =
    ∑ j, rate i j * (v j - v i)
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, hDiagonal, Finset.sum_mul]

theorem shortRangeGeneratorMatrix_comm (rate : ι → ι → ℝ)
    (hSym : ∀ i j, rate i j = rate j i) (i j : ι) :
    shortRangeGeneratorMatrix rate i j = shortRangeGeneratorMatrix rate j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · rw [shortRangeGeneratorMatrix_apply_of_ne rate hij,
      shortRangeGeneratorMatrix_apply_of_ne rate (Ne.symm hij), hSym i j]

/-- `universalityperturbation2`: absolute row mass is twice the
off-diagonal jump mass. -/
theorem shortRangeGeneratorMatrix_sum_abs_row (rate : ι → ι → ℝ)
    (hRate : ∀ i j, 0 ≤ rate i j) (i : ι) :
    (∑ j, |shortRangeGeneratorMatrix rate i j|) = 2 * ∑ j ∈ Finset.univ.erase i, rate i j := by
  have hSum : 0 ≤ ∑ j ∈ Finset.univ.erase i, rate i j :=
    Finset.sum_nonneg fun j _ => hRate i j
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), shortRangeGeneratorMatrix_diag, abs_neg,
    abs_of_nonneg hSum]
  have hOff : (∑ j ∈ Finset.univ.erase i, |shortRangeGeneratorMatrix rate i j|) =
      ∑ j ∈ Finset.univ.erase i, rate i j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hne := (Finset.ne_of_mem_erase hj).symm
    rw [shortRangeGeneratorMatrix_apply_of_ne rate hne, abs_of_nonneg (hRate i j)]
  rw [hOff, two_mul]

/-- `universalityperturbation2`: the discarded inverse-square jumps in
the Duhamel expansion have row absolute mass of order the reciprocal
cutoff (LSY v4 (4.59)). -/
theorem shortRangeGeneratorMatrix_sum_abs_row_le_of_dist {n radius : ℕ}
    (hRadius : 0 < radius) (rate : Fin n → Fin n → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hRate : ∀ i j, 0 ≤ rate i j)
    (hZero : ∀ i j, i ≠ j → Nat.dist i.val j.val ≤ radius → rate i j = 0)
    (hBound : ∀ i j, radius < Nat.dist i.val j.val →
      rate i j ≤ C * ((Nat.dist i.val j.val : ℝ)^2)⁻¹) (i : Fin n) :
    (∑ j, |shortRangeGeneratorMatrix rate i j|) ≤ 4 * C / (radius : ℝ) := by
  let A := Finset.univ.filter (fun j : Fin n => radius < Nat.dist i.val j.val)
  have hSub : A ⊆ Finset.univ.erase i := by
    intro j hj
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    intro h
    subst j
    have hDist := (Finset.mem_filter.mp hj).2
    rw [Nat.dist_self] at hDist
    omega
  have hRestricted : (∑ j ∈ A, rate i j) = ∑ j ∈ Finset.univ.erase i, rate i j := by
    apply Finset.sum_subset hSub
    intro j hj hNot
    apply hZero i j (Finset.ne_of_mem_erase hj).symm
    have h := hNot
    change j ∉ Finset.univ.filter (fun j : Fin n => radius < Nat.dist i.val j.val) at h
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using h
  rw [shortRangeGeneratorMatrix_sum_abs_row rate hRate, ← hRestricted]
  have hTail : (∑ j ∈ A, rate i j) ≤ C * (2 / (radius : ℝ)) := by
    calc
      _ ≤ ∑ j ∈ A, C * ((Nat.dist i.val j.val : ℝ)^2)⁻¹ := by
        apply Finset.sum_le_sum
        intro j hj
        exact hBound i j (Finset.mem_filter.mp hj).2
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_inv_sq_dist_gt_le i hRadius) hC
  exact (mul_le_mul_of_nonneg_left hTail (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end LevyProbe
