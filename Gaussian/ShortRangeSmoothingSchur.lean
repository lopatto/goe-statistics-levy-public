module

public import Gaussian.ShortRangeWeightedSmoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The squared-tail bound in the short-range smoothing energy estimate. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- `universalityperturbation2`: the finite Schur bound for a nonnegative
matrix, squared in counting-measure `L²` (LSY v4 (3.108)). -/
theorem sum_mulVec_sq_le_row_mul_col (P : Matrix ι ι ℝ) (v : ι → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) {row col : ℝ} (hRowNonneg : 0 ≤ row)
    (hRow : ∀ i, (∑ j, P i j) ≤ row) (hCol : ∀ j, (∑ i, P i j) ≤ col) :
    (∑ i, (P.mulVec v i)^2) ≤ (row * col) * (∑ j, (v j)^2) := by
  have hPoint (i : ι) : (P.mulVec v i)^2 ≤ row * ∑ j, P i j * (v j)^2 := by
    have h : (∑ j, P i j * v j)^2 ≤ (∑ j, P i j) * ∑ j, P i j * (v j)^2 := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      · exact fun j _ => hP i j
      · exact fun j _ => mul_nonneg (hP i j) (sq_nonneg _)
      · intro j _
        exact le_of_eq (by ring)
    exact h.trans (mul_le_mul_of_nonneg_right (hRow i)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hP i j) (sq_nonneg _)))
  calc
    _ ≤ ∑ i, row * ∑ j, P i j * (v j)^2 := Finset.sum_le_sum fun i _ => hPoint i
    _ = row * ∑ j, (∑ i, P i j) * (v j)^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ row * ∑ j, col * (v j)^2 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hCol j) (sq_nonneg _)) hRowNonneg
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc]

/-- `universalityperturbation2`: retaining the long range matrix outside
of the Dirichlet energy gives a quadratic error in its small row and
column masses (LSY v4 (3.107)–(3.109)). -/
theorem sum_sq_sub_mulVec_add_le_of_near_far (near far dominant : Matrix ι ι ℝ) (v : ι → ℝ)
    (hNear : ∀ i j, 0 ≤ near i j) (hFar : ∀ i j, 0 ≤ far i j)
    (hDominant : ∀ i j, near i j ≤ dominant i j)
    {error mass row col : ℝ} (hError : 0 ≤ error) (hMass : 0 ≤ mass) (hRowNonneg : 0 ≤ row)
    (hRowError : ∀ i, |(∑ j, (near + far) i j) - 1| ≤ error)
    (hRow : ∀ i, (∑ j, (near + far) i j) ≤ mass)
    (hFarRow : ∀ i, (∑ j, far i j) ≤ row) (hFarCol : ∀ j, (∑ i, far i j) ≤ col) :
    (∑ i, (v i - (near + far).mulVec v i)^2) ≤
      4 * mass * (∑ i, ∑ j, dominant i j * (v i - v j)^2) +
        (4 * (error + row)^2 + 2 * row * col) * (∑ i, (v i)^2) := by
  have hNearRow (i : ι) : (∑ j, near i j) ≤ mass :=
    (Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (hFar i j)).trans (hRow i)
  have hNearRowError (i : ι) : |(∑ j, near i j) - 1| ≤ error + row := by
    have hFarNonneg : 0 ≤ ∑ j, far i j := Finset.sum_nonneg fun j _ => hFar i j
    have hre : |((∑ j, near i j) + (∑ j, far i j)) - 1| ≤ error := by
      simpa only [Matrix.add_apply, Finset.sum_add_distrib] using hRowError i
    rw [show (∑ j, near i j) - 1 =
      ((∑ j, near i j) + (∑ j, far i j)) - 1 - (∑ j, far i j) by ring]
    calc
      _ ≤ |((∑ j, near i j) + (∑ j, far i j)) - 1| + |∑ j, far i j| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le
          (((∑ j, near i j) + (∑ j, far i j)) - 1) 0 (∑ j, far i j)
      _ ≤ _ := add_le_add hre (by simpa only [abs_of_nonneg hFarNonneg] using hFarRow i)
  have hNearBound := sum_sq_sub_mulVec_le_weighted_energy near v hNear
    (add_nonneg hError hRowNonneg) hNearRowError hNearRow
  have hDominated : (∑ i, ∑ j, near i j * (v i - v j)^2) ≤
      ∑ i, ∑ j, dominant i j * (v i - v j)^2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hDominant i j) (sq_nonneg _)
  have hEnergy := mul_le_mul_of_nonneg_left hDominated (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hMass)
  have hFarBound := sum_mulVec_sq_le_row_mul_col far v hFar hRowNonneg hFarRow hFarCol
  have hTriangle (i : ι) : (v i - (near + far).mulVec v i)^2 ≤
      2 * (v i - near.mulVec v i)^2 + 2 * (far.mulVec v i)^2 := by
    rw [Matrix.add_mulVec, Pi.add_apply]
    nlinarith only [sq_nonneg (v i - near.mulVec v i + far.mulVec v i)]
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hTriangle i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hSum
  nlinarith only [hNearBound, hEnergy, hFarBound, hSum]

end LevyProbe
