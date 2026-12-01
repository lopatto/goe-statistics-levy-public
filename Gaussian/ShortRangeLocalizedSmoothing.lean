module

public import Gaussian.ShortRangeSmoothingSchur
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The initial smoothing error with normalization needed only on the observed rows. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `universalityperturbation2`: the squared-tail smoothing estimate
restricted to the observation region. The dropped rows need neither a
normalization estimate nor a bound on their near-edge comparisons
(LSY v4 (3.106)–(3.109)). -/
theorem sum_sq_sub_mulVec_add_le_of_near_far_on (core : Finset ι)
    (near far dominant : Matrix ι ι ℝ) (v : ι → ℝ)
    (hNear : ∀ i ∈ core, ∀ j, 0 ≤ near i j) (hFar : ∀ i ∈ core, ∀ j, 0 ≤ far i j)
    (hDominant : ∀ i ∈ core, ∀ j, near i j ≤ dominant i j)
    {error row col : ℝ} (hError : 0 ≤ error) (hRowNonneg : 0 ≤ row)
    (hRowError : ∀ i ∈ core, |(∑ j, (near + far) i j) - 1| ≤ error)
    (hFarRow : ∀ i ∈ core, (∑ j, far i j) ≤ row)
    (hFarCol : ∀ j, (∑ i ∈ core, far i j) ≤ col) :
    (∑ i ∈ core, (v i - (near + far).mulVec v i)^2) ≤
      4 * (1 + error) * (∑ i ∈ core, ∑ j, dominant i j * (v i - v j)^2) +
        (4 * (error + row)^2 + 2 * row * col) * (∑ i, (v i)^2) := by
  let N : Matrix ι ι ℝ := fun i j => if i ∈ core then near i j else (1 : Matrix ι ι ℝ) i j
  let F : Matrix ι ι ℝ := fun i j => if i ∈ core then far i j else 0
  let D : Matrix ι ι ℝ := fun i j => if i ∈ core then dominant i j else (1 : Matrix ι ι ℝ) i j
  have hI (i j : ι) : 0 ≤ (1 : Matrix ι ι ℝ) i j := by simp [Matrix.one_apply]; split <;> positivity
  have hN (i j : ι) : 0 ≤ N i j := by
    by_cases hi : i ∈ core
    · simpa [N, hi] using hNear i hi j
    · simpa [N, hi] using hI i j
  have hF (i j : ι) : 0 ≤ F i j := by
    by_cases hi : i ∈ core
    · simpa [F, hi] using hFar i hi j
    · simp [F, hi]
  have hD (i j : ι) : N i j ≤ D i j := by
    by_cases hi : i ∈ core
    · simpa [N, D, hi] using hDominant i hi j
    · simp [N, D, hi]
  have hSumI (i : ι) : (∑ j, (1 : Matrix ι ι ℝ) i j) = 1 := by simp [Matrix.one_apply]
  have hNF (i j : ι) : (N + F) i j =
      if i ∈ core then (near + far) i j else (1 : Matrix ι ι ℝ) i j := by
    rw [Matrix.add_apply]
    by_cases hi : i ∈ core <;> simp [N, F, hi, Matrix.add_apply]
  have hRows (i : ι) : |(∑ j, (N + F) i j) - 1| ≤ error := by
    by_cases hi : i ∈ core
    · simpa [hNF, hi] using hRowError i hi
    · simp [hNF, hi, hSumI i, hError]
  have hMass (i : ι) : (∑ j, (N + F) i j) ≤ 1 + error := by
    linarith only [(abs_le.mp (hRows i)).2]
  have hFarR (i : ι) : (∑ j, F i j) ≤ row := by
    by_cases hi : i ∈ core
    · simpa [F, hi] using hFarRow i hi
    · simp [F, hi, hRowNonneg]
  have hSumMask (f : ι → ℝ) : (∑ i, if i ∈ core then f i else 0) = ∑ i ∈ core, f i := by
    rw [← Finset.sum_filter]
    simp
  have hFarC (j : ι) : (∑ i, F i j) ≤ col := by
    simpa only [F, hSumMask] using hFarCol j
  have hEnergy : (∑ i, ∑ j, D i j * (v i - v j)^2) =
      ∑ i ∈ core, ∑ j, dominant i j * (v i - v j)^2 := by
    rw [← hSumMask]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ core
    · simp [D, hi]
    · simp only [hi, ite_false, D]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hSquare : (∑ i, (v i - (N + F).mulVec v i)^2) =
      ∑ i ∈ core, (v i - (near + far).mulVec v i)^2 := by
    rw [← hSumMask]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ core
    · simp [Matrix.mulVec, dotProduct, hNF, hi]
    · have hDiag : (N + F).mulVec v i = v i := by
        simpa [Matrix.mulVec, dotProduct, hNF, hi] using
          congrFun (Matrix.one_mulVec v) i
      simp [hi, hDiag]
  have h := sum_sq_sub_mulVec_add_le_of_near_far N F D v hN hF hD
    hError (by positivity : 0 ≤ 1 + error) hRowNonneg hRows hMass hFarR hFarC
  rwa [hSquare, hEnergy] at h

end LevyProbe
