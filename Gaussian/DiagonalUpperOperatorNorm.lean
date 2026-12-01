module

public import Gaussian.GOESpectral

/-! The diagonal input has the same coordinate and Euclidean norm bound. -/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace LevyProbe

/-- On a diagonal upper-entry input, the coordinate norm used for the
padding error equals the Euclidean operator norm in regularity. -/
theorem norm_upperEntries_eq_euclidean_of_diagonal
    {n : ℕ} (x : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill x i j = 0) :
    ‖x‖ = ‖Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) (symmetricFill x)‖ := by
  let v (i : Fin n) := symmetricFill x i i
  have hMatrix : symmetricFill x = Matrix.diagonal v := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [v]
    · exact (hDiag i j h).trans (Matrix.diagonal_apply_ne v h).symm
  have hx : x = diagonalEntries v := symmetricFill_injective
    (hMatrix.trans (symmetricFill_diagonalEntries v).symm)
  have hEntries : ‖diagonalEntries v‖ = ‖v‖ := by
    refine le_antisymm ?_ ?_
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2
      intro ij
      unfold diagonalEntries
      split
      · exact norm_le_pi_norm v _
      · exact norm_zero.trans_le (norm_nonneg v)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (diagonalEntries v))).2
      intro i
      simpa only [diagonalEntries,ite_true] using
        norm_le_pi_norm (diagonalEntries v) (⟨(i,i),le_rfl⟩ : UpperIndex n)
  calc
    ‖x‖ = ‖v‖ := by rw [hx,hEntries]
    _ = _ := by rw [hMatrix,Matrix.l2_opNorm_toEuclideanCLM,Matrix.l2_opNorm_diagonal]

end LevyProbe
