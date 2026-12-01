module

public import Gaussian.GOEHermiteOddAugmentation

/-! The inverse of the odd augmented moment has only one boundary mode
coupled to the two extra coordinates. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory TauCeti
open scoped BigOperators Matrix

namespace LevyProbe

/-- The edge coefficient of the truncated Hermite derivative ladder. -/
def goeOddHermiteBoundary (p : ℕ) (i : Fin p) : ℝ :=
  if i.val + 1 = p then Real.sqrt ((p : ℝ) / 2) else 0

theorem sum_goeOddHermiteBoundary_mul (p : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin p, goeOddHermiteBoundary p i * f i.val) = Real.sqrt ((p : ℝ) / 2) * f (p - 1) := by
  classical
  cases p with
  | zero => simp
  | succ p =>
    rw [Finset.sum_eq_single (Fin.last p)]
    · simp [goeOddHermiteBoundary]
    · intro i _ hi
      have h : i.val + 1 ≠ p + 1 := fun h => hi (Fin.ext (Nat.add_right_cancel h))
      unfold goeOddHermiteBoundary
      rw [ite_eq_right h, zero_mul]
    · simp

/-- The only nonzero cross column of the inverse augmented moment. -/
def goeOddHermiteBoundaryColumn (p : ℕ) : Matrix (Fin p) (Fin 2) ℝ :=
  Matrix.of fun i j => if j = 0 then goeOddHermiteBoundary p i else 0

/-- The inverse on the last real mode and the added point. -/
def goeOddHermiteTailInverse (p : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let t := ∫ x, hermiteFunction p x
  !![0, -t⁻¹; t⁻¹, 0]

/-- `universalityperturbation2`: the exact odd inverse has the even
derivative matrix and a single cross-term from the last retained mode. -/
theorem inv_oddHermiteAugmentedSkewMoment_eq_boundary {p : ℕ} (hp : Even p) :
    (oddHermiteAugmentedSkewMoment p)⁻¹ =
      Matrix.fromBlocks (hermiteDerivativeMatrix p) (goeOddHermiteBoundaryColumn p)
        (-(goeOddHermiteBoundaryColumn p)ᵀ) (goeOddHermiteTailInverse p) := by
  let D := hermiteDerivativeMatrix p
  let P := oddHermiteAugmentationColumn p
  let E := goeOddHermiteBoundaryColumn p
  let J := oddHermiteAugmentationBlock p
  let J' := goeOddHermiteTailInverse p
  let t := ∫ x, hermiteFunction p x
  have ht : t ≠ 0 := by
    obtain ⟨m, hm⟩ := hp
    exact (show 0 < t from by
      simpa only [t, hm, two_mul] using integral_hermiteFunction_even_pos m).ne'
  have hJ : J⁻¹ = J' := by
    have hT : (∫ x, hermiteFunction p x) ≠ 0 := ht
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, J', oddHermiteAugmentationBlock, goeOddHermiteTailInverse, Matrix.mul_apply,
        Fin.sum_univ_two, hT]
  have hDP₀ (i : Fin p) : (D * P) i 0 = 0 := by
    simp [Matrix.mul_apply, P, oddHermiteAugmentationColumn]
  have hDP₁ (i : Fin p) : (D * P) i 1 = -(goeOddHermiteBoundary p i * t) := by
    have h := hermiteDerivativeMatrix_mulVec_integral i
    rw [Matrix.mul_apply]
    change (∑ j, D i j * (if (1 : Fin 2) = 0 then 0 else ∫ y, hermiteFunction j y)) = _
    simp only [one_ne_zero, ite_false]
    change (D *ᵥ (fun j => ∫ y, hermiteFunction j y)) i = _
    rw [h]
    by_cases hi : i.val + 1 = p <;> simp [goeOddHermiteBoundary, t, hi]
  have hDPJ : D * P * J⁻¹ = -E := by
    rw [hJ]
    ext i j
    fin_cases j
    · rw [Matrix.mul_apply, Fin.sum_univ_two, hDP₀, hDP₁]
      simp [J', goeOddHermiteTailInverse,
        E, goeOddHermiteBoundaryColumn, t, ht]
    · rw [Matrix.mul_apply, Fin.sum_univ_two, hDP₀, hDP₁]
      simp [J', goeOddHermiteTailInverse,
        E, goeOddHermiteBoundaryColumn]
  have hEP : E * Pᵀ = 0 := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two, E, P, goeOddHermiteBoundaryColumn, oddHermiteAugmentationColumn]
  have hDT : Dᵀ = -D := by
    ext i j
    exact hermiteDerivativeMatrix_skew p j i
  have hJT : (J⁻¹)ᵀ = -J⁻¹ := by
    rw [hJ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J', goeOddHermiteTailInverse]
  have hLower : -(J⁻¹ * (-Pᵀ) * D) = (D * P * J⁻¹)ᵀ := by
    simp only [Matrix.transpose_mul, hDT, hJT, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have hInv := inv_oddHermiteAugmentedSkewMoment hp
  change (oddHermiteAugmentedSkewMoment p)⁻¹ = Matrix.fromBlocks
    (D + D * P * J⁻¹ * (-Pᵀ) * D) (-(D * P * J⁻¹)) (-(J⁻¹ * (-Pᵀ) * D)) J⁻¹ at hInv
  rw [hLower, hDPJ, hJ] at hInv
  simpa only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hEP, Matrix.zero_mul, add_zero,
    Matrix.transpose_neg] using hInv

end LevyProbe
