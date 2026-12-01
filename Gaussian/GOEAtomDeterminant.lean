module

public import Gaussian.GOEAtomMoment
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.SymplecticGroup

/-! The finite atom update has an exact determinant reduction of dimension
twice the number of inserted points. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory TauCeti
open scoped BigOperators Matrix NNReal

namespace LevyProbe

/-- Hermite values and sign primitives at the inserted points, in that order. -/
def goeAtomHermiteFeatures {k : ℕ} (n : ℕ) (a : Fin k → ℝ) : Matrix (Fin n) (Fin k ⊕ Fin k) ℝ :=
  Matrix.of fun i j => Sum.elim (fun l => hermiteFunction i (a l))
    (fun l => hermiteSignPrimitive i (a l)) j

/-- The sign kernel restricted to the inserted atoms. -/
def goeAtomSigns {k : ℕ} (a : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => goeKernelSign (a i) (a j)

/-- Matrix of the quadratic and mixed terms of the atomic update. -/
def goeAtomUpdate {k : ℕ} (a : Fin k → ℝ) (t : ℝ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks (t ^ 2 • goeAtomSigns a) (t • 1) ((-t) • 1) 0

/-- Matrix of the inverse atom update at a nonzero mass. -/
def goeAtomUpdateInverse {k : ℕ} (a : Fin k → ℝ) (t : ℝ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks 0 ((-t⁻¹) • 1) (t⁻¹ • 1) (goeAtomSigns a)

private theorem goeAtomFeatures_mul_update_inl {k n : ℕ} (a : Fin k → ℝ) (t : ℝ)
    (i : Fin n) (j : Fin k) :
    (goeAtomHermiteFeatures n a * goeAtomUpdate a t) i (Sum.inl j) =
      t ^ 2 * (∑ l, hermiteFunction i (a l) * goeKernelSign (a l) (a j)) -
        t * hermiteSignPrimitive i (a j) := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, goeAtomHermiteFeatures, goeAtomUpdate,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul, goeAtomSigns]
  have h₁ : (∑ l, hermiteFunction i (a l) * (t ^ 2 * goeKernelSign (a l) (a j))) =
      t ^ 2 * (∑ l, hermiteFunction i (a l) * goeKernelSign (a l) (a j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have h₂ : (∑ l, hermiteSignPrimitive i (a l) * (-t * (1 : Matrix (Fin k) (Fin k) ℝ) l j)) =
      - (t * hermiteSignPrimitive i (a j)) := by
    simp [Matrix.one_apply, mul_ite, mul_comm]
  rw [h₁,h₂,sub_eq_add_neg]

private theorem goeAtomFeatures_mul_update_inr {k n : ℕ} (a : Fin k → ℝ) (t : ℝ)
    (i : Fin n) (j : Fin k) :
    (goeAtomHermiteFeatures n a * goeAtomUpdate a t) i (Sum.inr j) =
      t * hermiteFunction i (a j) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, goeAtomHermiteFeatures, goeAtomUpdate,
    Matrix.one_apply, mul_ite, mul_comm]

/-- `universalityperturbation2`: insertion at finitely many points is the
exact low-rank matrix update in Hermite value and primitive coordinates. -/
theorem goeAtomHermiteSkewMoment_eq_update {k : ℕ} (n : ℕ) (a : Fin k → ℝ) (t : ℝ≥0) :
    goeAtomHermiteSkewMoment n a t =
      hermiteSkewMomentMatrix n +
        goeAtomHermiteFeatures n a * goeAtomUpdate a t * (goeAtomHermiteFeatures n a)ᵀ := by
  ext i j
  rw [goeAtomHermiteSkewMoment_apply, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [goeAtomFeatures_mul_update_inl, goeAtomFeatures_mul_update_inr]
  simp only [Matrix.transpose_apply, goeAtomHermiteFeatures, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  have hLeft :
      (∑ l, ((t : ℝ) ^ 2 * (∑ m, hermiteFunction i (a m) * goeKernelSign (a m) (a l)) -
        (t : ℝ) * hermiteSignPrimitive i (a l)) * hermiteFunction j (a l)) =
        (t : ℝ) ^ 2 * (∑ m, ∑ l, hermiteFunction i (a m) * goeKernelSign (a m) (a l) *
          hermiteFunction j (a l)) -
        (t : ℝ) * ∑ l, hermiteSignPrimitive i (a l) * hermiteFunction j (a l) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro m _
      ring
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
  have hRight :
      (∑ l, (t : ℝ) * hermiteFunction i (a l) * hermiteSignPrimitive j (a l)) =
        (t : ℝ) * ∑ l, hermiteFunction i (a l) * hermiteSignPrimitive j (a l) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hLeft,hRight]
  ring

/-- `universalityperturbation2`: the inverse atom block contains only
reciprocal mass terms off-diagonal and the unscaled sign block. -/
theorem goeAtomUpdate_mul_inverse {k : ℕ} (a : Fin k → ℝ) {t : ℝ} (ht : t ≠ 0) :
    goeAtomUpdate a t * goeAtomUpdateInverse a t = 1 := by
  rw [goeAtomUpdate, goeAtomUpdateInverse, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  simp [smul_smul, pow_two, ht]

/-- `universalityperturbation2`: the atom block determinant is exactly the
mass to the power twice the number of points. -/
theorem det_goeAtomUpdate {k : ℕ} (a : Fin k → ℝ) (t : ℝ) :
    (goeAtomUpdate a t).det = t ^ (2 * k) := by
  have hBlock :
      goeAtomUpdate a t * Matrix.J (Fin k) ℝ =
        Matrix.fromBlocks (t • (1 : Matrix (Fin k) (Fin k) ℝ))
          (-(t ^ 2 • goeAtomSigns a)) 0 (t • 1) := by
    rw [goeAtomUpdate, Matrix.J, Matrix.fromBlocks_multiply]
    simp [neg_smul]
  calc
    _ = (goeAtomUpdate a t * Matrix.J (Fin k) ℝ).det := by
      rw [Matrix.det_mul,Matrix.det_J,mul_one]
    _ = _ := by
      rw [hBlock, Matrix.det_fromBlocks_zero₂₁]
      simp only [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, ← pow_add, two_mul]

/-- `universalityperturbation2`: the continuous skew determinant multiplied by
the regularized atomic determinant gives the perturbed determinant divided by
the exact power of the common mass. -/
theorem det_goeAtomHermiteSkewMoment {k n : ℕ} (a : Fin k → ℝ) (t : ℝ≥0) (ht : t ≠ 0)
    (hEven : Even n) :
    let P := goeAtomHermiteFeatures n a
    (goeAtomHermiteSkewMoment n a t).det =
      (hermiteSkewMomentMatrix n).det * (t : ℝ) ^ (2 * k) *
        (goeAtomUpdateInverse a t + Pᵀ * hermiteDerivativeMatrix n * P).det := by
  intro P
  let M := hermiteSkewMomentMatrix n
  let Q := goeAtomUpdate a t
  let W := Pᵀ * hermiteDerivativeMatrix n * P
  have hM := Matrix.isUnit_det_of_right_inverse (hermiteSkewMomentMatrix_mul_derivative hEven)
  have hQ := goeAtomUpdate_mul_inverse a (t := (t : ℝ)) (by exact_mod_cast ht)
  have hF : goeAtomHermiteSkewMoment n a t = M + P * (Q * Pᵀ) := by
    rw [goeAtomHermiteSkewMoment_eq_update]
    exact congrArg (fun A => M + A) (Matrix.mul_assoc _ _ _)
  rw [hF, Matrix.det_add_mul _ _ hM, inv_hermiteSkewMomentMatrix hEven]
  have hN : 1 + Q * Pᵀ * hermiteDerivativeMatrix n * P =
      Q * (goeAtomUpdateInverse a t + W) := by
    rw [Matrix.mul_add,hQ]
    simp only [W, Matrix.mul_assoc]
  rw [hN, Matrix.det_mul, det_goeAtomUpdate, mul_assoc]

end LevyProbe
