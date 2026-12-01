module

public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Ring

/-! Frobenius bounds for the column factors flanking a resolvent block inverse. -/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius

namespace LevyProbe

/-- Bounding each column in Euclidean norm converts an entrywise bound on
the middle matrix into the Frobenius bound for the resulting sandwich. -/
theorem norm_frobenius_mul_mul_transpose_le_of_column_bounds
    {J I : Type*} [Fintype J] [Fintype I]
    (P : Matrix J I ℂ) (M : Matrix I I ℂ) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hCol : ∀ i, Real.sqrt (∑ j, ‖P j i‖^2) ≤ C)
    (hEntry : ∀ i j, ‖M i j‖ ≤ D) :
    ‖P*M*Pᵀ‖ ≤ (Fintype.card I : ℝ)^2*D*C^2 := by
  have hEq : P*M*Pᵀ =
      ∑ i, ∑ j, M i j • vecMulVec (fun u => P u i) (fun u => P u j) := by
    ext u v
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,
      Matrix.sum_apply,Matrix.vecMulVec_apply,smul_eq_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  have hNorm (i j : I) :
      ‖vecMulVec (fun u => P u i) (fun u => P u j)‖ =
        Real.sqrt (∑ u, ‖P u i‖^2)*Real.sqrt (∑ u, ‖P u j‖^2) := by
    have h : 0 ≤ ∑ u, ‖P u i‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,← Real.sqrt_mul h]
    congr 1
    simp only [Matrix.vecMulVec_apply,norm_mul,Real.rpow_two,mul_pow]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
  have hTerm (i j : I) : ‖M i j • vecMulVec (fun u => P u i) (fun u => P u j)‖ ≤ D*C^2 := by
    rw [norm_smul,hNorm,pow_two]
    exact mul_le_mul (hEntry i j) (mul_le_mul (hCol i) (hCol j) (by positivity) hC)
      (by positivity) hD
  rw [hEq]
  calc
    _ ≤ ∑ i, ‖∑ j, M i j • vecMulVec (fun u => P u i) (fun u => P u j)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : I, ∑ _j : I, D*C^2 := Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hTerm i j)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

end LevyProbe
