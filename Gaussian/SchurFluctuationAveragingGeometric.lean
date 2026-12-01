module

public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

/-! A finite geometric expansion with a uniform remainder in the row-sum norm. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix.Norms.Operator

namespace LevyProbe

/-- For an invertible subtraction with matrix norm at most one half, the
inverse has operator norm at most two. -/
theorem norm_matrix_inv_one_sub_le_two {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (K : Matrix J J ℂ) (hUnit : IsUnit (1-K).det) (hK : ‖K‖ ≤ 1/2) :
    ‖(1-K)⁻¹‖ ≤ 2 := by
  let B := (1-K)⁻¹
  have h : B*(1-K) = 1 := Matrix.nonsing_inv_mul _ hUnit
  rw [Matrix.mul_sub,Matrix.mul_one] at h
  have hB : B = 1+B*K := by
    exact (sub_eq_iff_eq_add.mp h)
  have hUpper : ‖B‖ ≤ 1+‖B‖*‖K‖ := by
    calc
      _ = ‖1+B*K‖ := congrArg norm hB
      _ ≤ ‖(1 : Matrix J J ℂ)‖+‖B*K‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_one]
        exact add_le_add le_rfl (Matrix.linfty_opNorm_mul _ _)
  have hMul := mul_le_mul_of_nonneg_left hK (norm_nonneg B)
  linarith only [hUpper,hMul]

/-- In the row-sum matrix norm, the remainder after r finite geometric terms
is at most twice the r-th power of the perturbation size. -/
theorem norm_matrix_inv_one_sub_sub_geometric_le {J : Type*}
    [Fintype J] [DecidableEq J] [Nonempty J]
    (K : Matrix J J ℂ) (hUnit : IsUnit (1-K).det) (hK : ‖K‖ ≤ 1/2) (r : ℕ) :
    ‖(1-K)⁻¹ - ∑ k ∈ Finset.range r, K^k‖ ≤ 2*‖K‖^r := by
  let B := (1-K)⁻¹
  have hSum := congrArg (B * ·) (mul_neg_geom_sum K r)
  change B*((1-K)*∑ k ∈ Finset.range r, K^k) = B*(1-K^r) at hSum
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hUnit,Matrix.mul_sub,Matrix.mul_one] at hSum
  have hTail : B - ∑ k ∈ Finset.range r, K^k = B*K^r := by
    rw [hSum,sub_sub_cancel]
  change ‖B - ∑ k ∈ Finset.range r, K^k‖ ≤ _
  rw [hTail]
  exact (Matrix.linfty_opNorm_mul _ _).trans
    (mul_le_mul (norm_matrix_inv_one_sub_le_two K hUnit hK) (norm_pow_le K r)
      (norm_nonneg _) (by norm_num))

end LevyProbe
