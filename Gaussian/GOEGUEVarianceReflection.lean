module

public import Gaussian.GOEGUECountVariance
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-! Reflection symmetry of the Hermite count variance. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set TauCeti
open scoped BigOperators

namespace LevyProbe

private theorem hermiteRestrictionGram_Iio_neg_apply (n : ℕ) (a : ℝ) (i j : Fin n) :
    hermiteRestrictionGram n (Iio (-a)) i j =
      ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val) * hermiteRestrictionGram n (Ici a) i j := by
  let f (x : ℝ) := hermiteFunction i x * hermiteFunction j x
  change (∫ x in Iio (-a), f x) = _ * ∫ x in Ici a, f x
  have hReflect := integral_comp_neg_Iic (-a) f
  rw [neg_neg, integral_Iic_eq_integral_Iio] at hReflect
  let c : ℝ := (-1) ^ i.val * (-1) ^ j.val
  have hMul (x : ℝ) : f (-x) = c * f x := by
    unfold f c
    rw [hermiteFunction_neg, hermiteFunction_neg]
    ring
  simp_rw [hMul] at hReflect
  rw [integral_const_mul, ← integral_Ici_eq_integral_Ioi] at hReflect
  change (∫ x in Iio (-a), f x) = c * ∫ x in Ici a, f x
  calc
    _ = (c * c) * ∫ x in Iio (-a), f x := by
      have hi : ((-1 : ℝ) ^ i.val) ^ 2 = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        norm_num
      have hj : ((-1 : ℝ) ^ j.val) ^ 2 = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        norm_num
      unfold c
      rw [← pow_two, mul_pow, hi, hj, one_mul, one_mul]
    _ = _ := by rw [mul_assoc, hReflect]

/-- At opposite cuts, the Hermite count variance is the same. -/
theorem trace_hermiteRestrictionGram_Iio_neg_variance (n : ℕ) (a : ℝ) :
    (hermiteRestrictionGram n (Iio (-a)) * (1 - hermiteRestrictionGram n (Iio (-a)))).trace =
      (hermiteRestrictionGram n (Iio a) * (1 - hermiteRestrictionGram n (Iio a))).trace := by
  let A := hermiteRestrictionGram n (Iio a)
  let B := hermiteRestrictionGram n (Ici a)
  let U := hermiteRestrictionGram n (Iio (-a))
  let v (i : Fin n) : ℝ := (-1) ^ i.val
  have hComp : A + B = 1 := by
    simpa only [A, B, compl_Iio] using hermiteRestrictionGram_add_compl n (measurableSet_Iio (a := a))
  have hU (i j : Fin n) : U i j = v i * v j * B i j := hermiteRestrictionGram_Iio_neg_apply n a i j
  have hv (i : Fin n) : v i ^ 2 = 1 := by
    unfold v
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hvOne (i j : Fin n) : (1 : Matrix (Fin n) (Fin n) ℝ) i j =
      v i * v j * (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    rw [Matrix.one_apply]
    split
    · rename_i hij
      subst j
      rw [← pow_two, hv, mul_one]
    · rw [mul_zero]
  have hDiff (i j : Fin n) : (1 - U) i j = v i * v j * A i j := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hComp
    simp only [Matrix.add_apply] at h
    rw [Matrix.sub_apply, hU, hvOne i j, ← h]
    ring
  have hB : 1 - A = B := by rw [sub_eq_iff_eq_add, add_comm, hComp]
  change (U * (1 - U)).trace = (A * (1 - A)).trace
  rw [hB, Matrix.trace_mul_comm A B]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hU, hDiff]
  calc
    _ = v i ^ 2 * v j ^ 2 * (B i j * A j i) := by ring
    _ = _ := by rw [hv, hv, one_mul, one_mul]

end LevyProbe
