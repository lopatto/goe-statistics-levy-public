module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted smoothing errors for a positive sampled short-range kernel. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

private theorem sq_sum_weighted_le (w d : ι → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∑ j, w j * d j)^2 ≤ (∑ j, w j) * ∑ j, w j * (d j)^2 := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
  · exact fun j _ => hw j
  · exact fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  · intro j _
    exact le_of_eq (by ring)

/-- `universalityperturbation2`: quantify the squared error of smoothing
by a positive matrix whose rows have mass close to one. -/
theorem sum_sq_sub_mulVec_le_weighted_energy (P : Matrix ι ι ℝ) (v : ι → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) {error mass : ℝ} (hError : 0 ≤ error)
    (hRowError : ∀ i, |(∑ j, P i j) - 1| ≤ error)
    (hRow : ∀ i, (∑ j, P i j) ≤ mass) :
    (∑ i, (v i - P.mulVec v i)^2) ≤
      2 * error^2 * (∑ i, (v i)^2) +
        2 * mass * (∑ i, ∑ j, P i j * (v i - v j)^2) := by
  have hTerm (i : ι) : (v i - P.mulVec v i)^2 ≤
      (2 * error^2) * (v i)^2 + (2 * mass) * ∑ j, P i j * (v i - v j)^2 := by
    let S := ∑ j, P i j
    let d (j : ι) := v i - v j
    let T := ∑ j, P i j * d j
    have hExpand : v i - P.mulVec v i = (1 - S) * v i + T := by
      unfold S T d Matrix.mulVec dotProduct
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    have hRowSquare : (1 - S)^2 ≤ error^2 := by
      have h := hRowError i
      change |S - 1| ≤ error at h
      rw [← abs_sub_comm] at h
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (1 - S)) hError).mpr h
    have hMass : T^2 ≤ mass * ∑ j, P i j * (d j)^2 :=
      (sq_sum_weighted_le (P i) d (hP i)).trans
        (mul_le_mul_of_nonneg_right (hRow i)
          (Finset.sum_nonneg fun j _ => mul_nonneg (hP i j) (sq_nonneg _)))
    have hInit := mul_le_mul_of_nonneg_right hRowSquare (sq_nonneg (v i))
    rw [hExpand]
    change ((1 - S) * v i + T)^2 ≤ _
    have hSquare : ((1 - S) * v i + T)^2 ≤ 2 * ((1 - S) * v i)^2 + 2 * T^2 := by
      nlinarith only [sq_nonneg ((1 - S) * v i - T)]
    refine hSquare.trans ?_
    change 2 * ((1 - S) * v i)^2 + 2 * T^2 ≤
      (2 * error^2) * (v i)^2 + (2 * mass) * ∑ j, P i j * (d j)^2
    nlinarith only [hInit, hMass]
  refine (Finset.sum_le_sum fun i _ => hTerm i).trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- `universalityperturbation2`: the part of the smoothing energy carried
by a kernel with small row and column masses is controlled by the norm
of the starting vector. -/
theorem sum_weighted_diff_sq_le_of_row_col (P : Matrix ι ι ℝ) (v : ι → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) {row col : ℝ}
    (hRow : ∀ i, (∑ j, P i j) ≤ row) (hCol : ∀ j, (∑ i, P i j) ≤ col) :
    (∑ i, ∑ j, P i j * (v i - v j)^2) ≤
      2 * (row + col) * (∑ i, (v i)^2) := by
  have hRowSum : (∑ i, ∑ j, P i j * (v i)^2) ≤ row * (∑ i, (v i)^2) := by
    rw [Finset.mul_sum]
    simp only [← Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hRow i) (sq_nonneg _)
  have hColSum : (∑ i, ∑ j, P i j * (v j)^2) ≤ col * (∑ j, (v j)^2) := by
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    simp only [← Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hCol j) (sq_nonneg _)
  calc
    _ ≤ ∑ i, ∑ j, P i j * (2 * (v i)^2 + 2 * (v j)^2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (v i + v j)]) (hP i j)
    _ = ∑ i, ∑ j, (2 * (P i j * (v i)^2) + 2 * (P i j * (v j)^2)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 2 * (∑ i, ∑ j, P i j * (v i)^2) + 2 * (∑ i, ∑ j, P i j * (v j)^2) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      have h := add_le_add (mul_le_mul_of_nonneg_left hRowSum (by norm_num : (0 : ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left hColSum (by norm_num : (0 : ℝ) ≤ 2))
      nlinarith only [h]

/-- `universalityperturbation2`: split the initial smoothing error into
the Dirichlet energy of short edges and a norm error from the missing
mass and the long edges (LSY v4 Lemma 3.13). -/
theorem sum_sq_sub_mulVec_le_of_near_far (P near far : Matrix ι ι ℝ) (v : ι → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hFar : ∀ i j, 0 ≤ far i j)
    (hSplit : ∀ i j, P i j ≤ near i j + far i j)
    {error mass row col : ℝ} (hError : 0 ≤ error) (hMass : 0 ≤ mass)
    (hRowError : ∀ i, |(∑ j, P i j) - 1| ≤ error)
    (hRow : ∀ i, (∑ j, P i j) ≤ mass)
    (hFarRow : ∀ i, (∑ j, far i j) ≤ row)
    (hFarCol : ∀ j, (∑ i, far i j) ≤ col) :
    (∑ i, (v i - P.mulVec v i)^2) ≤
      2 * mass * (∑ i, ∑ j, near i j * (v i - v j)^2) +
        (2 * error^2 + 4 * mass * (row + col)) * (∑ i, (v i)^2) := by
  have hSplitSum : (∑ i, ∑ j, P i j * (v i - v j)^2) ≤
      (∑ i, ∑ j, near i j * (v i - v j)^2) + (∑ i, ∑ j, far i j * (v i - v j)^2) := by
    calc
      _ ≤ ∑ i, ∑ j, (near i j + far i j) * (v i - v j)^2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hSplit i j) (sq_nonneg _)
      _ = _ := by simp only [add_mul, Finset.sum_add_distrib]
  have hFarSum := sum_weighted_diff_sq_le_of_row_col far v hFar hFarRow hFarCol
  have hBound := sum_sq_sub_mulVec_le_weighted_energy P v hP hError hRowError hRow
  have hEnergy := mul_le_mul_of_nonneg_left
    (hSplitSum.trans (add_le_add (le_refl _) hFarSum)) (show 0 ≤ 2 * mass by positivity)
  nlinarith only [hBound, hEnergy]

end LevyProbe
