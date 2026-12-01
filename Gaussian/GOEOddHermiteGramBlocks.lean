module

public import Gaussian.GOEOddHermiteGram
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The derivative and primitive blocks of the exact odd GOE Gram. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory TauCeti
open scoped BigOperators Matrix

namespace LevyProbe

/-- The upper-right block of the odd GOE matrix kernel. -/
def goeOddMomentSD (p : ℕ) (x y : ℝ) : ℝ :=
  goeOddHermiteBilinear p (fun i => goeExtendedHermite (p + 1) i (x : WithTop ℝ))
    (fun j => goeExtendedHermite (p + 1) j (y : WithTop ℝ))

/-- The odd integrated block before subtracting the antisymmetric sign term. -/
def goeOddMomentIS (p : ℕ) (x y : ℝ) : ℝ :=
  -goeOddHermiteBilinear p (fun i => goeExtendedHermitePrimitive (p + 1) i x)
    (fun j => goeExtendedHermitePrimitive (p + 1) j y)

/-- The odd upper-right block is the negative derivative of the scalar block. -/
theorem hasDerivAt_goeOddMomentS_right (p : ℕ) (x y : ℝ) :
    HasDerivAt (goeOddMomentS p x) (-goeOddMomentSD p x y) y := by
  unfold goeOddMomentS goeOddMomentSD
  simp_rw [goeOddHermiteBilinear_eq_sum]
  refine (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_).neg
  exact (hasDerivAt_goeExtendedHermitePrimitive (p + 1) j y).const_mul _

private theorem hasDerivAt_goeOddMomentIS_left (p : ℕ) (x y : ℝ) :
    HasDerivAt (fun z => goeOddMomentIS p z y) (goeOddMomentS p x y) x := by
  unfold goeOddMomentIS goeOddMomentS
  simp_rw [goeOddHermiteBilinear_eq_sum]
  refine (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_).neg
  exact ((hasDerivAt_goeExtendedHermitePrimitive (p + 1) i x).mul_const _).mul_const _

/-- The odd integrated block vanishes at coinciding points. -/
theorem goeOddMomentIS_diag {p : ℕ} (hp : Even p) (x : ℝ) : goeOddMomentIS p x x = 0 := by
  unfold goeOddMomentIS
  linarith only [goeOddHermiteBilinear_swap hp
    (fun i => goeExtendedHermitePrimitive (p + 1) i x)
    (fun i => goeExtendedHermitePrimitive (p + 1) i x)]

/-- The odd integrated block is the interval primitive of its scalar block. -/
theorem goeOddMomentIS_eq_integral {p : ℕ} (hp : Even p) (x y : ℝ) :
    goeOddMomentIS p x y = ∫ z in y..x, goeOddMomentS p z y := by
  have hc : Continuous (fun z => goeOddMomentS p z y) := by
    simp_rw [goeOddMomentS_eq_projection_add hp]
    exact (continuous_finsetSum _ (fun j _ => (continuous_hermiteFunction j).mul continuous_const)).add
      ((continuous_hermiteFunction p).mul continuous_const)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_goeOddMomentIS_left p t y) (hc.intervalIntegrable y x)
  rw [goeOddMomentIS_diag hp, sub_zero] at h
  exact h.symm

private theorem goeExtendedFeatureGram_apply {p k : ℕ} (a : Fin k → ℝ) (u v : Fin k ⊕ Fin k) :
    let P := goeExtendedAtomFeatures (p + 1) a
    (Pᵀ * (goeExtendedSkewMoment (p + 1) volume)⁻¹ * P) u v =
      goeOddHermiteBilinear p (fun i => P i u) (fun i => P i v) := by
  intro P
  rw [goeOddHermiteBilinear_eq_sum]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- `universalityperturbation2`: after the common two-block determinant
conversion, the odd atom determinant has the scalar, derivative, and
integrated kernel blocks. -/
theorem det_goeOddAtomLimitMatrix_eq_momentBlocks {p k : ℕ} (hp : Even p) (a : Fin k → ℝ) :
    let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => goeOddMomentSD p (a i) (a j)
    let B : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => goeOddMomentS p (a i) (a j)
    let C : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => goeOddMomentIS p (a i) (a j) - goeKernelSign (a i) (a j)
    (goeOddAtomLimitMatrix p a).det = (Matrix.fromBlocks B A C Bᵀ).det := by
  intro A B C
  let P := goeExtendedAtomFeatures (p + 1) a
  let G := Pᵀ * (goeExtendedSkewMoment (p + 1) volume)⁻¹ * P
  have hA (i j : Fin k) : G (Sum.inl i) (Sum.inl j) = A i j := by
    rw [show G (Sum.inl i) (Sum.inl j) = _ from goeExtendedFeatureGram_apply a (Sum.inl i) (Sum.inl j)]
    rfl
  have hB (i j : Fin k) : G (Sum.inl i) (Sum.inr j) = -(B i j) := by
    rw [show G (Sum.inl i) (Sum.inr j) = _ from goeExtendedFeatureGram_apply a (Sum.inl i) (Sum.inr j)]
    change _ = -(-_)
    rw [neg_neg]
    rfl
  have hFlip (i j : Fin k) : G (Sum.inr i) (Sum.inl j) = B j i := by
    rw [show G (Sum.inr i) (Sum.inl j) = _ from goeExtendedFeatureGram_apply a (Sum.inr i) (Sum.inl j),
      goeOddHermiteBilinear_swap hp]
    rfl
  have hI (i j : Fin k) : G (Sum.inr i) (Sum.inr j) = -goeOddMomentIS p (a i) (a j) := by
    rw [show G (Sum.inr i) (Sum.inr j) = _ from goeExtendedFeatureGram_apply a (Sum.inr i) (Sum.inr j),
      goeOddMomentIS, neg_neg]
    rfl
  have hW : goeOddAtomLimitMatrix p a = Matrix.fromBlocks A (-B) Bᵀ (-C) := by
    ext i j
    rcases i with (i | i) <;> rcases j with (j | j)
    · change 0 + G (Sum.inl i) (Sum.inl j) = A i j
      rw [zero_add, hA]
    · change 0 + G (Sum.inl i) (Sum.inr j) = -(B i j)
      rw [zero_add, hB]
    · change 0 + G (Sum.inr i) (Sum.inl j) = B j i
      rw [zero_add, hFlip]
    · change goeKernelSign (a i) (a j) + G (Sum.inr i) (Sum.inr j) =
        -(goeOddMomentIS p (a i) (a j) - goeKernelSign (a i) (a j))
      rw [hI]
      ring
  have hJ : -Matrix.J (Fin k) ℝ =
      Matrix.fromBlocks 0 (1 : Matrix (Fin k) (Fin k) ℝ) (-1) 0 := by
    ext i j
    rcases i with (i | i) <;> rcases j with (j | j) <;> simp [Matrix.J]
  have hMultiply : goeOddAtomLimitMatrix p a * (-Matrix.J (Fin k) ℝ) =
      Matrix.fromBlocks B A C Bᵀ := by
    rw [hW, hJ, Matrix.fromBlocks_multiply]
    simp
  have hdetJ : (-Matrix.J (Fin k) ℝ).det = 1 := by
    rw [Matrix.det_neg, Matrix.det_J, mul_one, Fintype.card_sum, Fintype.card_fin, ← two_mul, pow_mul]
    norm_num
  have hEq := congrArg Matrix.det hMultiply
  rw [Matrix.det_mul, hdetJ, mul_one] at hEq
  exact hEq

/-- `universalityperturbation2`: the normalized finite odd GOE factorial
density has the exact squared matrix kernel in oscillator coordinates. -/
theorem sq_goeAtomPartitionCoefficient_odd_eq_momentBlocks {p k : ℕ} (hp : Even p) (a : Fin k → ℝ) :
    let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => goeOddMomentSD p (a i) (a j)
    let B : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => goeOddMomentS p (a i) (a j)
    let C : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => goeOddMomentIS p (a i) (a j) - goeKernelSign (a i) (a j)
    (goeAtomPartitionCoefficient (p + 1) a) ^ 2 = (Matrix.fromBlocks B A C Bᵀ).det :=
  (sq_goeAtomPartitionCoefficient_odd_eq_limitMatrix hp a).trans (det_goeOddAtomLimitMatrix_eq_momentBlocks hp a)

end LevyProbe
