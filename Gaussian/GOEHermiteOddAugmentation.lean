module

public import Gaussian.GOEHermiteIntegralLadder
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The odd Hermite skew moment matrix has the same even block and a
two-dimensional augmentation with nonzero determinant. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory TauCeti
open scoped BigOperators Matrix

namespace LevyProbe

/-- The two final columns consist of the zero cross-moment column for the
last even Hermite mode and the column of full-line integrals. -/
def oddHermiteAugmentationColumn (p : ℕ) : Matrix (Fin p) (Fin 2) ℝ :=
  Matrix.of fun i j => if j = 0 then 0 else ∫ x, hermiteFunction i x

/-- The skew block on the last even mode and the added de Bruijn coordinate. -/
def oddHermiteAugmentationBlock (p : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let t := ∫ x, hermiteFunction p x
  !![0, t; -t, 0]

/-- The odd skew moment matrix after using the vanishing last-mode cross moments. -/
def oddHermiteAugmentedSkewMoment (p : ℕ) : Matrix (Fin p ⊕ Fin 2) (Fin p ⊕ Fin 2) ℝ :=
  let P := oddHermiteAugmentationColumn p
  Matrix.fromBlocks (hermiteSkewMomentMatrix p) P (-Pᵀ) (oddHermiteAugmentationBlock p)

private theorem oddHermiteAugmentation_schur_zero (p : ℕ) :
    let P := oddHermiteAugmentationColumn p
    Pᵀ * hermiteDerivativeMatrix p * P = 0 := by
  intro P
  let D := hermiteDerivativeMatrix p
  have hD : Dᵀ = -D := by
    ext i j
    exact hermiteDerivativeMatrix_skew p j i
  have hSkew : (Pᵀ * D * P)ᵀ = -(Pᵀ * D * P) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hD, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
  have hrow (i : Fin 2) : (Pᵀ * D * P) 0 i = 0 := by
    simp [Matrix.mul_apply, P, oddHermiteAugmentationColumn, Matrix.of_apply]
  have hcol (i : Fin 2) : (Pᵀ * D * P) i 0 = 0 := by
    simp [Matrix.mul_apply, P, oddHermiteAugmentationColumn, Matrix.of_apply]
  have hDiag : (Pᵀ * D * P) 1 1 = 0 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) hSkew
    change (Pᵀ * D * P) 1 1 = -(Pᵀ * D * P) 1 1 at h
    linarith only [h]
  ext i j
  fin_cases i <;> fin_cases j
  · exact hrow 0
  · exact hrow 1
  · exact hcol 1
  · exact hDiag

/-- `universalityperturbation2`: the odd augmented skew moment determinant
factors as the even moment determinant times the square of the last integral. -/
theorem det_oddHermiteAugmentedSkewMoment {p : ℕ} (hp : Even p) :
    (oddHermiteAugmentedSkewMoment p).det =
      (hermiteSkewMomentMatrix p).det * (∫ x, hermiteFunction p x) ^ 2 := by
  let M := hermiteSkewMomentMatrix p
  let D := hermiteDerivativeMatrix p
  let P := oddHermiteAugmentationColumn p
  let J := oddHermiteAugmentationBlock p
  let _ : Invertible M := invertibleOfRightInverse M D (hermiteSkewMomentMatrix_mul_derivative hp)
  have hInv : ⅟M = D := by rw [Matrix.invOf_eq_nonsing_inv, inv_hermiteSkewMomentMatrix hp]
  have hSchur : J - (-Pᵀ) * ⅟M * P = J := by
    rw [hInv, Matrix.neg_mul, Matrix.neg_mul]
    have hz : Pᵀ * D * P = 0 := oddHermiteAugmentation_schur_zero p
    rw [hz, neg_zero, sub_zero]
  change (Matrix.fromBlocks M P (-Pᵀ) J).det = _
  rw [Matrix.det_fromBlocks₁₁, hSchur]
  congr 1
  simp [J, oddHermiteAugmentationBlock, Matrix.det_fin_two]
  ring

/-- `universalityperturbation2`: the augmented odd-size skew moment matrix is
invertible because the final even Hermite integral is positive. -/
theorem isUnit_oddHermiteAugmentedSkewMoment {p : ℕ} (hp : Even p) :
    IsUnit (oddHermiteAugmentedSkewMoment p) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_oddHermiteAugmentedSkewMoment hp]
  have hM := Matrix.isUnit_det_of_right_inverse (hermiteSkewMomentMatrix_mul_derivative hp)
  obtain ⟨m, rfl⟩ := hp
  have hPos : 0 < ∫ x, hermiteFunction (m + m) x := by
    simpa only [two_mul] using integral_hermiteFunction_even_pos m
  exact hM.mul (isUnit_iff_ne_zero.2 (pow_ne_zero _ hPos.ne'))

/-- `universalityperturbation2`: exact Schur form of the inverse of the odd
augmented skew moment matrix. -/
theorem inv_oddHermiteAugmentedSkewMoment {p : ℕ} (hp : Even p) :
    let P := oddHermiteAugmentationColumn p
    let D := hermiteDerivativeMatrix p
    let J := oddHermiteAugmentationBlock p
    (oddHermiteAugmentedSkewMoment p)⁻¹ =
      Matrix.fromBlocks (D + D * P * J⁻¹ * (-Pᵀ) * D) (-(D * P * J⁻¹))
        (-(J⁻¹ * (-Pᵀ) * D)) J⁻¹ := by
  intro P D J
  let M := hermiteSkewMomentMatrix p
  let _ : Invertible M := invertibleOfRightInverse M D (hermiteSkewMomentMatrix_mul_derivative hp)
  have hInv : M⁻¹ = D := inv_hermiteSkewMomentMatrix hp
  have hSchur' : J - (-Pᵀ) * D * P = J := by
    rw [Matrix.neg_mul, Matrix.neg_mul, oddHermiteAugmentation_schur_zero p, neg_zero, sub_zero]
  have hSchur : J - (-Pᵀ) * ⅟M * P = J := by
    rw [Matrix.invOf_eq_nonsing_inv, hInv]
    exact hSchur'
  have hJ : IsUnit J := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    obtain ⟨m, hm⟩ := hp
    have hPos : 0 < ∫ x, hermiteFunction p x := by
      simpa only [hm, two_mul] using integral_hermiteFunction_even_pos m
    simp [J, oddHermiteAugmentationBlock, Matrix.det_fin_two, hPos.ne']
  let _ : Invertible (J - (-Pᵀ) * ⅟M * P) := by
    rw [hSchur]
    exact Classical.choice hJ.nonempty_invertible
  let _ : Invertible (Matrix.fromBlocks M P (-Pᵀ) J) :=
    Matrix.fromBlocks₁₁Invertible M P (-Pᵀ) J
  have h := Matrix.invOf_fromBlocks₁₁_eq M P (-Pᵀ) J
  simp only [Matrix.invOf_eq_nonsing_inv, hInv, hSchur'] at h
  exact h

end LevyProbe
