module

public import Gaussian.GOEOddHermiteGramBlocks
public import Gaussian.GOEHermiteOddKernel
public import Gaussian.GOEUnfoldedAtomDensity

/-! The odd GOE factorial density in the explicit oscillator kernel convention. -/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace LevyProbe

private def goeOddAtomBlockEquiv (k : ℕ) : (Fin k ⊕ Fin k) ≃ (Fin k × Fin 2) where
  toFun := Sum.elim (fun i => (i, 0)) (fun i => (i, 1))
  invFun := fun p => if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by rintro ⟨i,j⟩; fin_cases j <;> rfl

/-- `universalityperturbation2`: the exact odd oscillator factorial density
has square equal to the determinant of the explicit odd Hermite matrix kernel. -/
theorem sq_goeAtomPartitionCoefficient_odd_eq_rawKernel {p k : ℕ} (hp : Even p) (a : Fin k → ℝ) :
    (goeAtomPartitionCoefficient (p + 1) a) ^ 2 =
      (Matrix.of fun i j : Fin k × Fin 2 =>
        goeOddHermiteRawKernel p (a i.1) (a j.1) i.2 j.2).det := by
  have hS (x y : ℝ) : goeOddMomentS p x y = goeOddHermiteS p x y :=
    goeOddMomentS_eq_projection_add hp x y
  have hSD (x y : ℝ) : goeOddMomentSD p x y = goeOddHermiteSD p x y := by
    have h := hasDerivAt_goeOddMomentS_right p x y
    rw [funext (hS x)] at h
    exact neg_injective (h.unique (hasDerivAt_goeOddHermiteS_right p x y))
  have hIS (x y : ℝ) : goeOddMomentIS p x y = goeOddHermiteIS p x y := by
    rw [goeOddMomentIS_eq_integral hp, goeOddHermiteIS]
    simp_rw [hS]
  let K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ := Matrix.of fun i j =>
    goeOddHermiteRawKernel p (a i.1) (a j.1) i.2 j.2
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => goeOddMomentSD p (a i) (a j)
  let B : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => goeOddMomentS p (a i) (a j)
  let C : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    goeOddMomentIS p (a i) (a j) - goeKernelSign (a i) (a j)
  have hK : K.submatrix (goeOddAtomBlockEquiv k) (goeOddAtomBlockEquiv k) = Matrix.fromBlocks B A C Bᵀ := by
    ext i j
    rcases i with (i | i) <;> rcases j with (j | j)
    · change goeOddHermiteS p (a i) (a j) = goeOddMomentS p (a i) (a j)
      exact (hS _ _).symm
    · change goeOddHermiteSD p (a i) (a j) = goeOddMomentSD p (a i) (a j)
      exact (hSD _ _).symm
    · change goeOddHermiteIS p (a i) (a j) - goeKernelSign (a i) (a j) =
        goeOddMomentIS p (a i) (a j) - goeKernelSign (a i) (a j)
      rw [hIS]
    · change goeOddHermiteS p (a j) (a i) = goeOddMomentS p (a j) (a i)
      exact (hS _ _).symm
  have h := sq_goeAtomPartitionCoefficient_odd_eq_momentBlocks hp a
  change (goeAtomPartitionCoefficient (p + 1) a) ^ 2 = (Matrix.fromBlocks B A C Bᵀ).det at h
  rw [← hK, Matrix.det_submatrix_equiv_self] at h
  exact h

/-- The balancing conjugation leaves the odd determinant unchanged apart
from the Jacobian to the power twice the number of marked coordinates. -/
theorem det_goeOddHermiteUnfoldedKernel {p k : ℕ} (a : Fin k → ℝ) :
    (Matrix.of fun i j : Fin k × Fin 2 => goeOddHermiteUnfoldedKernel p (a i.1) (a j.1) i.2 j.2).det =
      goeHermiteMicroscopicScale (p + 1) ^ (2 * k) * (Matrix.of fun i j : Fin k × Fin 2 =>
        goeOddHermiteRawKernel p (goeHermiteMicroscopicScale (p + 1) * a i.1)
          (goeHermiteMicroscopicScale (p + 1) * a j.1) i.2 j.2).det := by
  classical
  let d := goeHermiteMicroscopicScale (p + 1)
  have hd : 0 < d := goeHermiteMicroscopicScale_pos (Nat.succ_pos p)
  let b (i : Fin k × Fin 2) := if i.2 = 0 then d else 1
  let A : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ :=
    Matrix.of fun i j => goeOddHermiteRawKernel p (d * a i.1) (d * a j.1) i.2 j.2
  have hSign (x y : ℝ) : goeKernelSign (d * x) (d * y) = goeKernelSign x y := by
    simp only [goeKernelSign, mul_lt_mul_iff_of_pos_left hd]
  have hMat : (Matrix.of fun i j : Fin k × Fin 2 => goeOddHermiteUnfoldedKernel p (a i.1) (a j.1) i.2 j.2) =
      Matrix.diagonal b * (d • A) * Matrix.diagonal (fun i => (b i)⁻¹) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    rcases i with ⟨i, u⟩
    rcases j with ⟨j, v⟩
    fin_cases u <;> fin_cases v <;>
      simp [goeOddHermiteUnfoldedKernel, goeOddHermiteRawKernel, d, b, A, hSign] <;>
      field_simp [show goeHermiteMicroscopicScale (p + 1) ≠ 0 from hd.ne']
  have hProd : (∏ i : Fin k × Fin 2, b i) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => by dsimp [b]; split_ifs <;> positivity)
  rw [hMat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Matrix.det_smul, Finset.prod_inv_distrib, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  change (∏ i : Fin k × Fin 2, b i) * (d ^ (k * 2) * A.det) * (∏ i : Fin k × Fin 2, b i)⁻¹ =
    d ^ (2 * k) * A.det
  rw [Nat.mul_comm k 2]
  field_simp [hProd]

/-- `universalityperturbation2`: the actual unfolded odd GOE factorial
density is the nonnegative square root of the balanced kernel determinant. -/
theorem goeUnfoldedAtomDensity_eq_sqrt_oddKernel {p k : ℕ} (hp : Even p) (a : Fin k → ℝ) :
    goeUnfoldedAtomDensity (p + 1) k a = Real.sqrt
      (Matrix.of fun i j : Fin k × Fin 2 => goeOddHermiteUnfoldedKernel p (a i.1) (a j.1) i.2 j.2).det := by
  have h : (goeUnfoldedAtomDensity (p + 1) k a) ^ 2 =
      (Matrix.of fun i j : Fin k × Fin 2 => goeOddHermiteUnfoldedKernel p (a i.1) (a j.1) i.2 j.2).det := by
    rw [goeUnfoldedAtomDensity, det_goeOddHermiteUnfoldedKernel, mul_pow, ← pow_mul, Nat.mul_comm k 2,
      sq_goeAtomPartitionCoefficient_odd_eq_rawKernel hp]
    rfl
  rw [← h, Real.sqrt_sq (goeUnfoldedAtomDensity_nonneg (Nat.succ_pos p) a)]

end LevyProbe
