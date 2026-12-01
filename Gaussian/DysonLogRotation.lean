module

public import Gaussian.MatrixBrownianDysonGrid

/-! A fixed two-coordinate rotation identifies a diagonal difference with an off-diagonal entry. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

private def logPairRotationMatrix {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  let a : ℝ := Real.sqrt 2 / 2
  Matrix.of fun k l =>
    if k = i then (if l = i then a else 0) + (if l = j then -a else 0)
    else if k = j then (if l = i then a else 0) + (if l = j then a else 0)
    else if l = k then 1 else 0

private theorem logPairRotationMatrix_mem {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    logPairRotationMatrix i j ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  have hSq : (Real.sqrt 2 / 2)^2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext k l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, logPairRotationMatrix, Matrix.of_apply,
    Matrix.one_apply]
  by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hli : l = i <;>
    by_cases hlj : l = j <;> by_cases hkl : k = l <;>
    simp_all [eq_comm, add_mul, mul_add, ite_mul, mul_ite, Finset.sum_add_distrib, Finset.sum_ite_eq']
    <;> nlinarith [hSq]

/-- The difference between two diagonal entries is twice a rotated off-diagonal entry.
The fixed rotation is usable inside any measurable choice of eigenframe. -/
theorem exists_orthogonalConjugation_offDiagonal_eq_half_diagonalDifference {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) :
    ∃ U : Matrix.orthogonalGroup (Fin n) ℝ, ∀ w : UpperEntries n,
      symmetricFill (orthogonalConjugation U w) i j =
        (symmetricFill w i i - symmetricFill w j j) / 2 := by
  refine ⟨⟨logPairRotationMatrix i j, logPairRotationMatrix_mem hij⟩, ?_⟩
  intro w
  rw [symmetricFill_orthogonalConjugation]
  change (logPairRotationMatrix i j * symmetricFill w * (logPairRotationMatrix i j)ᵀ) i j = _
  have hSq : (Real.sqrt 2 / 2)^2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hSym : symmetricFill w j i = symmetricFill w i j := by
    simp [symmetricFill, min_comm j i, max_comm j i]
  simp [Matrix.mul_apply, Matrix.transpose_apply, logPairRotationMatrix, hij, hij.symm,
    add_mul, mul_add, ite_mul, mul_ite, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq, hSym]
  linear_combination (symmetricFill w i i - symmetricFill w j j) * hSq

/-- Two successive orthogonal conjugations compose in the same order on upper entries. -/
theorem orthogonalConjugation_mul_apply {n : ℕ}
    (U V : Matrix.orthogonalGroup (Fin n) ℝ) (w : UpperEntries n) :
    orthogonalConjugation (U * V) w = orthogonalConjugation U (orthogonalConjugation V w) := by
  have hMul : (↑(U * V) : Matrix (Fin n) (Fin n) ℝ) =
      (U : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ) := rfl
  have hFill : symmetricFill (orthogonalConjugation (U * V) w) =
      symmetricFill (orthogonalConjugation U (orthogonalConjugation V w)) := by
    simp only [symmetricFill_orthogonalConjugation, hMul, Matrix.transpose_mul,
      Matrix.mul_assoc]
  funext q
  simpa only [symmetricFill, min_eq_left q.property, max_eq_right q.property] using
    congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A q.val.1 q.val.2) hFill

end LevyProbe
