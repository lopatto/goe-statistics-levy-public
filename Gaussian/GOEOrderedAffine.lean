module

public import Gaussian.GOESpectralProjectorNoise
public import Gaussian.GOEInterlacing

/-! Exact positive affine transport of the ascending finite matrix spectrum. -/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix

namespace LevyProbe

theorem diagonalEntries_add {n : ℕ} (d e : Fin n → ℝ) :
    diagonalEntries (d+e) = diagonalEntries d+diagonalEntries e := by
  funext q
  unfold diagonalEntries
  by_cases h : q.val.1 = q.val.2 <;> simp [h]

theorem diagonalEntries_smul {n : ℕ} (a : ℝ) (d : Fin n → ℝ) :
    diagonalEntries (a • d) = a • diagonalEntries d := by
  funext q
  unfold diagonalEntries
  by_cases h : q.val.1 = q.val.2 <;> simp [h]

private theorem orthogonalConjugation_diagonalConst {n : ℕ}
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (b : ℝ) :
    orthogonalConjugation U (diagonalEntries (fun _ => b)) = diagonalEntries (fun _ => b) := by
  apply symmetricFill_injective
  have hD : Matrix.diagonal (fun _ : Fin n => b) = b • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,h]
  have hU : (U : Matrix (Fin n) (Fin n) ℝ)*(U : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self U
  rw [symmetricFill_orthogonalConjugation,symmetricFill_diagonalEntries,hD,
    Matrix.mul_smul,mul_one,Matrix.smul_mul,hU]

/-- Translating the entire matrix by a scalar identity translates every
ascending rank by the identical scalar. -/
theorem ascendingGOEEigenvalue_add_diagonalConst {n : ℕ} (x : UpperEntries n) (b : ℝ) :
    ascendingGOEEigenvalue (x+diagonalEntries (fun _ => b)) =
      ascendingGOEEigenvalue x+(fun _ => b) := by
  let U := ascendingGOEFrame n x
  let d := ascendingGOEEigenvalue x
  let c : Fin n → ℝ := fun _ => b
  have hD : Monotone d := by
    intro i j hij
    exact sortedEigenvalue_antitone x (Fin.rev_le_rev.mpr hij)
  have hSum : Monotone (d+c) := hD.add monotone_const
  have hDiag : orthogonalConjugation U (diagonalEntries d) = x :=
    (Classical.choose_spec (exists_measurable_orthogonalConjugation_ascending n)).2 x
  change ascendingGOEEigenvalue (x+diagonalEntries c) = d+c
  rw [show x+diagonalEntries c = orthogonalConjugation U (diagonalEntries (d+c)) from by
    rw [diagonalEntries_add,map_add,hDiag,orthogonalConjugation_diagonalConst U b]]
  rw [ascendingGOEEigenvalue_orthogonalConjugation,ascendingGOEEigenvalue_diagonalEntries hSum]

/-- An increasing affine matrix transformation preserves each rank and
performs that same affine transformation on its eigenvalue. -/
theorem ascendingGOEEigenvalue_affine {n : ℕ} (x : UpperEntries n) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) :
    ascendingGOEEigenvalue (a • x+diagonalEntries (fun _ => b)) =
      a • ascendingGOEEigenvalue x+(fun _ => b) := by
  rw [ascendingGOEEigenvalue_add_diagonalConst]
  congr 1
  funext i
  exact sortedEigenvalue_smul ha x i.rev

end LevyProbe
