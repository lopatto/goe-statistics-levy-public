module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Abel

/-! Coordinate inclusion identifies masked blocks with padded matrices. -/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace LevyProbe

/-- Matrix of the inclusion of a selected set of coordinate vectors. -/
def coordinateInclusion {I W : Type*} [DecidableEq I] (e : W → I) : Matrix I W ℂ :=
  (1 : Matrix I I ℂ).submatrix id e

theorem coordinateInclusion_transpose {I W : Type*} [DecidableEq I] (e : W → I) :
    (coordinateInclusion e)ᵀ = (1 : Matrix I I ℂ).submatrix e id := by
  ext w i
  by_cases h : i = e w
  · simp [coordinateInclusion,Matrix.one_apply,h]
  · simp [coordinateInclusion,h,Ne.symm h]

theorem matrix_mul_coordinateInclusion {I W J : Type*} [Fintype I] [DecidableEq I]
    (e : W → I) (A : Matrix J I ℂ) :
    A*coordinateInclusion e = A.submatrix id e := by
  simpa [coordinateInclusion] using Matrix.mul_submatrix_one (Equiv.refl I) e A

theorem coordinateInclusion_transpose_mul_matrix {I W J : Type*} [Fintype I] [DecidableEq I]
    (e : W → I) (A : Matrix I J ℂ) :
    (coordinateInclusion e)ᵀ*A = A.submatrix e id := by
  rw [coordinateInclusion_transpose]
  simpa using Matrix.one_submatrix_mul e (Equiv.refl I) A

theorem coordinateInclusion_transpose_mul_self {I W : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq W] (e : W → I) (he : Function.Injective e) :
    (coordinateInclusion e)ᵀ*coordinateInclusion e = 1 := by
  rw [coordinateInclusion_transpose_mul_matrix]
  exact Matrix.submatrix_one e he

/-- Projection on the selected coordinate indices. -/
theorem coordinateInclusion_mul_transpose {I W : Type*} [Fintype W] [DecidableEq I]
    (e : W → I) (he : Function.Injective e) (m : I → Prop) [DecidablePred m]
    (hm : ∀ i, m i ↔ ∃ w, e w = i) :
    coordinateInclusion e*(coordinateInclusion e)ᵀ =
      diagonal fun i => if m i then 1 else 0 := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,coordinateInclusion,Matrix.submatrix_apply,
    id_eq,Matrix.one_apply,Matrix.diagonal_apply]
  by_cases hi : m i
  · obtain ⟨w,hw⟩ := (hm i).mp hi
    subst i
    rw [Finset.sum_eq_single w]
    · by_cases h : e w = j
      · subst j
        simp [hi]
      · simp [h,Ne.symm h]
    · intro a _ ha
      have hn : e w ≠ e a := fun h => ha (he h).symm
      simp [hn]
    · simp
  · have hn (a : W) : i ≠ e a := fun h => hi ((hm i).2 ⟨a,h.symm⟩)
    simp [hi,hn]

/-- Compressing a square matrix to the selected sites and padding by zero
agrees with masking both of its indices. -/
theorem coordinateInclusion_mul_compression_mul_transpose {I W : Type*} [Fintype I]
    [Fintype W] [DecidableEq I] (e : W → I) (he : Function.Injective e)
    (m : I → Prop) [DecidablePred m] (hm : ∀ i, m i ↔ ∃ w, e w = i)
    (A : Matrix I I ℂ) :
    coordinateInclusion e*(A.submatrix e e)*(coordinateInclusion e)ᵀ =
      Matrix.of fun i j => if m i ∧ m j then A i j else 0 := by
  let E := coordinateInclusion e
  have hSub : A.submatrix e e = Eᵀ*A*E := by
    rw [matrix_mul_coordinateInclusion,coordinateInclusion_transpose_mul_matrix]
    rfl
  rw [hSub]
  change E*(Eᵀ*A*E)*Eᵀ = _
  calc
    _ = (E*Eᵀ)*A*(E*Eᵀ) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [coordinateInclusion_mul_transpose e he m hm]
      ext i j
      by_cases hi : m i <;> by_cases hj : m j <;>
        simp [Matrix.diagonal_mul,Matrix.mul_diagonal,hi,hj]

/-- Padding an inverse by the identity on the discarded coordinates gives
the inverse of the padded shifted matrix. -/
theorem inverse_one_sub_padded_compression {I W : Type*} [Fintype I] [Fintype W]
    [DecidableEq I] [DecidableEq W] (e : W → I) (he : Function.Injective e)
    (K : Matrix I I ℂ) (C : Matrix W W ℂ) (hC : (1-K.submatrix e e)*C = 1) :
    let E := coordinateInclusion e
    let Q := E*Eᵀ
    let N := 1-E*(K.submatrix e e)*Eᵀ
    IsUnit N.det ∧ N⁻¹ = E*C*Eᵀ+(1-Q) := by
  intro E Q N
  let B := K.submatrix e e
  let R := 1-Q
  have hE : Eᵀ*E = 1 := coordinateInclusion_transpose_mul_self e he
  have hER : Eᵀ*R = 0 := by
    change Eᵀ*(1-E*Eᵀ) = 0
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hE,Matrix.one_mul,sub_self]
  have hRE : R*E = 0 := by
    change (1-E*Eᵀ)*E = 0
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hE,Matrix.mul_one,sub_self]
  have hQR : Q*R = 0 := by
    change E*Eᵀ*R = 0
    rw [Matrix.mul_assoc,hER,Matrix.mul_zero]
  have hRR : R*R = R := by
    change (1-Q)*R = R
    rw [Matrix.sub_mul,Matrix.one_mul,hQR,sub_zero]
  have hN : N = E*(1-B)*Eᵀ+R := by
    change 1-E*B*Eᵀ = E*(1-B)*Eᵀ+(1-E*Eᵀ)
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
    abel
  have hMain : (E*(1-B)*Eᵀ)*(E*C*Eᵀ) = Q := by
    calc
      _ = E*((1-B)*(Eᵀ*E)*C)*Eᵀ := by simp only [Matrix.mul_assoc]
      _ = Q := by rw [hE,Matrix.mul_one,hC,Matrix.mul_one]
  have hFirst : (E*(1-B)*Eᵀ)*R = 0 := by
    rw [Matrix.mul_assoc,hER,Matrix.mul_zero]
  have hSecond : R*(E*C*Eᵀ) = 0 := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hRE,Matrix.zero_mul,Matrix.zero_mul]
  have hInv : N*(E*C*Eᵀ+R) = 1 := by
    rw [hN,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hMain,hFirst,hSecond,hRR,add_zero,zero_add]
    unfold R
    abel
  exact ⟨Matrix.isUnit_det_of_right_inverse hInv,Matrix.inv_eq_right_inv hInv⟩

end LevyProbe
