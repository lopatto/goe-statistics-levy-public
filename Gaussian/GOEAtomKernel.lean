module

public import Gaussian.GOEAtomDeterminant
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.LinearAlgebra.SymplecticGroup

/-! The leading determinant after atom insertion is exactly the finite
even-GOE Hermite matrix kernel determinant. -/

@[expose] public section

noncomputable section

open Filter Matrix TauCeti
open scoped BigOperators Matrix NNReal Topology

namespace LevyProbe

private theorem sum_hermiteDerivativeMatrix_function_eq_goeHermiteSD {n : ℕ}
    (hn : 0 < n) (he : Even n) (x y : ℝ) :
    (∑ i : Fin n, ∑ j : Fin n,
      hermiteFunction i x * hermiteDerivativeMatrix n i j * hermiteFunction j y) =
        goeHermiteSD n x y := by
  have hD : HasDerivAt (hermiteSkewMomentS n x)
      (-(∑ i : Fin n, ∑ j : Fin n,
          hermiteFunction i x * (hermiteSkewMomentMatrix n)⁻¹ i j * hermiteFunction j y)) y := by
    unfold hermiteSkewMomentS
    refine HasDerivAt.neg (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_)
    exact (hasDerivAt_hermiteSignPrimitive j y).const_mul _
  rw [funext (hermiteSkewMomentS_eq_goeHermiteS hn he x),inv_hermiteSkewMomentMatrix he] at hD
  exact neg_injective (hD.unique (hasDerivAt_goeHermiteS_right n x y))

private theorem goeAtomFeatureGram_apply {n k : ℕ} (a : Fin k → ℝ) (u v : Fin k ⊕ Fin k) :
    let P := goeAtomHermiteFeatures n a
    (Pᵀ * hermiteDerivativeMatrix n * P) u v =
      ∑ i : Fin n, ∑ j : Fin n, P i u * hermiteDerivativeMatrix n i j * P j v := by
  intro P
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

private def goeAtomBlockEquiv (k : ℕ) : (Fin k ⊕ Fin k) ≃ (Fin k × Fin 2) where
  toFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  invFun := fun p => if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by rintro ⟨i,j⟩; fin_cases j <;> rfl

/-- The regularized determinant's matrix at infinite atom mass. -/
def goeAtomLimitMatrix {k : ℕ} (n : ℕ) (a : Fin k → ℝ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  let P := goeAtomHermiteFeatures n a
  Matrix.fromBlocks 0 0 0 (goeAtomSigns a) + Pᵀ * hermiteDerivativeMatrix n * P

/-- `universalityperturbation2`: exact identification of the limiting atom
determinant, with the sign and derivative blocks in the raw kernel convention. -/
theorem det_goeAtomLimitMatrix_eq_rawKernel {k n : ℕ} (a : Fin k → ℝ) (hn : 0 < n) (he : Even n) :
    (goeAtomLimitMatrix n a).det =
      (Matrix.of fun i j : Fin k × Fin 2 =>
        goeHermiteRawKernel n (a i.1) (a j.1) i.2 j.2).det := by
  let P := goeAtomHermiteFeatures n a
  let G := Pᵀ * hermiteDerivativeMatrix n * P
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => goeHermiteSD n (a i) (a j)
  let B : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => goeHermiteS n (a i) (a j)
  let C : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    goeHermiteIS n (a i) (a j) - goeKernelSign (a i) (a j)
  have hA (i j : Fin k) : G (Sum.inl i) (Sum.inl j) = A i j := by
    rw [show G (Sum.inl i) (Sum.inl j) = _ from goeAtomFeatureGram_apply a (Sum.inl i) (Sum.inl j)]
    exact sum_hermiteDerivativeMatrix_function_eq_goeHermiteSD hn he (a i) (a j)
  have hB (i j : Fin k) : G (Sum.inl i) (Sum.inr j) = -(B i j) := by
    rw [show G (Sum.inl i) (Sum.inr j) = _ from goeAtomFeatureGram_apply a (Sum.inl i) (Sum.inr j)]
    change (∑ p : Fin n, ∑ q : Fin n, hermiteFunction p (a i) *
      hermiteDerivativeMatrix n p q * hermiteSignPrimitive q (a j)) = -goeHermiteS n (a i) (a j)
    rw [← hermiteSkewMomentS_eq_goeHermiteS hn he,hermiteSkewMomentS,inv_hermiteSkewMomentMatrix he,neg_neg]
  have hD : (hermiteDerivativeMatrix n)ᵀ = -hermiteDerivativeMatrix n := by
    ext i j
    exact hermiteDerivativeMatrix_skew n j i
  have hSkew : Gᵀ = -G := by
    simp only [G, Matrix.transpose_mul, Matrix.transpose_transpose, hD,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hFlip (i j : Fin k) : G (Sum.inr i) (Sum.inl j) = B j i := by
    have h := congrArg (fun W : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ =>
      W (Sum.inl j) (Sum.inr i)) hSkew
    change G (Sum.inr i) (Sum.inl j) = -G (Sum.inl j) (Sum.inr i) at h
    rw [h,hB,neg_neg]
  have hI (i j : Fin k) : G (Sum.inr i) (Sum.inr j) = -goeHermiteIS n (a i) (a j) := by
    rw [show G (Sum.inr i) (Sum.inr j) = _ from goeAtomFeatureGram_apply a (Sum.inr i) (Sum.inr j)]
    change (∑ p : Fin n, ∑ q : Fin n, hermiteSignPrimitive p (a i) *
      hermiteDerivativeMatrix n p q * hermiteSignPrimitive q (a j)) = -goeHermiteIS n (a i) (a j)
    rw [← hermiteSkewMomentIS_eq_goeHermiteIS hn he,hermiteSkewMomentIS,inv_hermiteSkewMomentMatrix he,neg_neg]
  have hW : goeAtomLimitMatrix n a = Matrix.fromBlocks A (-B) Bᵀ (-C) := by
    ext i j
    rcases i with (i | i) <;> rcases j with (j | j)
    · change 0 + G (Sum.inl i) (Sum.inl j) = A i j
      rw [zero_add,hA]
    · change 0 + G (Sum.inl i) (Sum.inr j) = -(B i j)
      rw [zero_add,hB]
    · change 0 + G (Sum.inr i) (Sum.inl j) = B j i
      rw [zero_add,hFlip]
    · change goeKernelSign (a i) (a j) + G (Sum.inr i) (Sum.inr j) =
        -(goeHermiteIS n (a i) (a j) - goeKernelSign (a i) (a j))
      rw [hI]
      ring
  let K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ := Matrix.of fun i j =>
    goeHermiteRawKernel n (a i.1) (a j.1) i.2 j.2
  have hK : K.submatrix (goeAtomBlockEquiv k) (goeAtomBlockEquiv k) =
      Matrix.fromBlocks B A C Bᵀ := by
    ext i j
    rcases i with (i | i) <;> rcases j with (j | j) <;> rfl
  have hJ : -Matrix.J (Fin k) ℝ =
      Matrix.fromBlocks 0 (1 : Matrix (Fin k) (Fin k) ℝ) (-1) 0 := by
    ext i j
    rcases i with (i | i) <;> rcases j with (j | j) <;>
      simp [Matrix.J]
  have hMultiply : goeAtomLimitMatrix n a * (-Matrix.J (Fin k) ℝ) =
      K.submatrix (goeAtomBlockEquiv k) (goeAtomBlockEquiv k) := by
    rw [hW,hJ,hK,Matrix.fromBlocks_multiply]
    simp
  have hdetJ : (-Matrix.J (Fin k) ℝ).det = 1 := by
    rw [Matrix.det_neg,Matrix.det_J,mul_one,Fintype.card_sum,Fintype.card_fin,← two_mul,pow_mul]
    norm_num
  have hEq := congrArg Matrix.det hMultiply
  rw [Matrix.det_mul,hdetJ,mul_one,Matrix.det_submatrix_equiv_self] at hEq
  exact hEq

/-- `universalityperturbation2`: the determinantal contribution of the
maximal number of inserted points equals the raw Hermite kernel determinant. -/
theorem tendsto_goeAtomHermiteSkewMoment_normalized_det {k n : ℕ} (a : Fin k → ℝ)
    (hn : 0 < n) (he : Even n) :
    Tendsto (fun t : ℝ => (goeAtomHermiteSkewMoment n a t.toNNReal).det /
      ((hermiteSkewMomentMatrix n).det * t ^ (2 * k))) atTop
        (𝓝 (Matrix.of fun i j : Fin k × Fin 2 =>
          goeHermiteRawKernel n (a i.1) (a j.1) i.2 j.2).det) := by
  let P := goeAtomHermiteFeatures n a
  let G := Pᵀ * hermiteDerivativeMatrix n * P
  have hInv : Tendsto (goeAtomUpdateInverse a) atTop
      (𝓝 (Matrix.fromBlocks 0 0 0 (goeAtomSigns a))) := by
    apply tendsto_pi_nhds.2
    intro i
    apply tendsto_pi_nhds.2
    intro j
    rcases i with (i | i) <;> rcases j with (j | j)
    · exact tendsto_const_nhds
    · change Tendsto (fun t : ℝ => -t⁻¹ * (1 : Matrix (Fin k) (Fin k) ℝ) i j) atTop (𝓝 0)
      simpa only [zero_mul,neg_zero] using
        (tendsto_inv_atTop_zero.neg.mul_const ((1 : Matrix (Fin k) (Fin k) ℝ) i j))
    · change Tendsto (fun t : ℝ => t⁻¹ * (1 : Matrix (Fin k) (Fin k) ℝ) i j) atTop (𝓝 0)
      simpa only [zero_mul] using
        (tendsto_inv_atTop_zero.mul_const ((1 : Matrix (Fin k) (Fin k) ℝ) i j))
    · exact tendsto_const_nhds
  have hDet : Tendsto (fun t => (goeAtomUpdateInverse a t + G).det) atTop
      (𝓝 (goeAtomLimitMatrix n a).det) :=
    (continuous_id.matrix_det.tendsto _).comp (hInv.add tendsto_const_nhds)
  rw [det_goeAtomLimitMatrix_eq_rawKernel a hn he] at hDet
  refine hDet.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hNN : t.toNNReal ≠ 0 := by exact ne_of_gt (Real.toNNReal_pos.mpr ht)
  have hM := (Matrix.isUnit_det_of_right_inverse (hermiteSkewMomentMatrix_mul_derivative he)).ne_zero
  have h := det_goeAtomHermiteSkewMoment a t.toNNReal hNN he
  dsimp only at h
  rw [Real.coe_toNNReal t ht.le] at h
  rw [h]
  field_simp [hM,ht.ne']; rfl

end LevyProbe
