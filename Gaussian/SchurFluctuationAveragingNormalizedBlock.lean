module

public import Gaussian.SchurFluctuationAveragingSelection

/-! A diagonal normalization turns each deleted block into a masked
perturbation of the identity in a common ambient index space. -/

@[expose] public section

noncomputable section

open Matrix

namespace LevyProbe

private theorem diagonal_mul_inverse_eq_one {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → ℂ) (hf : ∀ i, f i ≠ 0) :
    diagonal f*diagonal (fun i => (f i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  simp only [mul_inv_cancel₀ (hf _)]
  exact Matrix.diagonal_one

/-- The block correction after deleting finitely many sites is a sandwich
of the inverse of the normalized, zero-padded deleted block. -/
theorem normalized_block_inverse_sandwich {I W J : Type*} [Fintype I] [Fintype W]
    [DecidableEq I] [DecidableEq W]
    (A : Matrix J J ℂ) (hSym : ∀ a b, A a b = A b a)
    (v : I → J) (e : W → I) (he : Function.Injective e)
    (m : I → Prop) [DecidablePred m] (hm : ∀ i, m i ↔ ∃ w, e w = i)
    (h d : I → ℂ) (hh : ∀ i, h i ≠ 0) (hd : ∀ i, d i ≠ 0)
    (hUnit : IsUnit (A.submatrix (v ∘ e) (v ∘ e)).det) :
    let P := A.submatrix id v * diagonal (fun j => (h j)⁻¹)
    let K := 1 - diagonal (fun j => (h j*d j)⁻¹) * A.submatrix v v * diagonal (fun j => (h j)⁻¹)
    let P' := Matrix.of fun a j => if m j then P a j else 0
    let K' := Matrix.of fun j l => if m j ∧ m l then K j l else 0
    let D := diagonal fun j => (d j)⁻¹
    IsUnit (1-K').det ∧
      P'*(1-K')⁻¹*D*P'ᵀ =
        A.submatrix id (v ∘ e)*(A.submatrix (v ∘ e) (v ∘ e))⁻¹*
          A.submatrix (v ∘ e) id := by
  intro P K P' K' D
  let E := coordinateInclusion e
  let Q := E*Eᵀ
  let H := diagonal fun j => h (e j)
  let H' := diagonal fun j => (h (e j))⁻¹
  let L := diagonal fun j => h (e j)*d (e j)
  let L' := diagonal fun j => (h (e j)*d (e j))⁻¹
  let D' := diagonal fun j => (d (e j))⁻¹
  let A₀ := A.submatrix (v ∘ e) (v ∘ e)
  let C := H*A₀⁻¹*L
  have hH₁ : H*H' = 1 := diagonal_mul_inverse_eq_one _ (fun j => hh (e j))
  have hH₂ : H'*H = 1 := mul_eq_one_comm.mp hH₁
  have hL₁ : L'*L = 1 :=
    mul_eq_one_comm.mp (diagonal_mul_inverse_eq_one _ (fun j => mul_ne_zero (hh (e j)) (hd (e j))))
  have hLD : L*D' = H := by
    unfold L D' H
    rw [Matrix.diagonal_mul_diagonal]
    simp only [mul_assoc,mul_inv_cancel₀ (hd _),mul_one]
  have hComp : 1 - K.submatrix e e = L'*A₀*H' := by
    unfold K L' A₀ H'
    ext i j
    simp only [Matrix.sub_apply,Matrix.submatrix_apply,Matrix.one_apply,he.eq_iff,
      Matrix.mul_diagonal,Matrix.diagonal_mul,Function.comp_apply,sub_sub_cancel]
  have hC : (1-K.submatrix e e)*C = 1 := by
    rw [hComp]
    calc
      _ = L'*(A₀*((H'*H)*A₀⁻¹))*L := by unfold C; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hH₂,Matrix.one_mul,Matrix.mul_nonsing_inv _ hUnit,Matrix.mul_one,hL₁]
  have hPad := inverse_one_sub_padded_compression e he K C hC
  change IsUnit (1-E*(K.submatrix e e)*Eᵀ).det ∧
    (1-E*(K.submatrix e e)*Eᵀ)⁻¹ = E*C*Eᵀ+(1-Q) at hPad
  rw [coordinateInclusion_mul_compression_mul_transpose e he m hm K] at hPad
  change IsUnit (1-K').det ∧ (1-K')⁻¹ = E*C*Eᵀ+(1-Q) at hPad
  refine ⟨hPad.1,?_⟩
  have hE : Eᵀ*E = 1 := coordinateInclusion_transpose_mul_self e he
  have hQE : Q*E = E := by unfold Q; rw [Matrix.mul_assoc,hE,Matrix.mul_one]
  have hQ₂ : Q*Q = Q := by
    change Q*(E*Eᵀ) = _
    rw [← Matrix.mul_assoc,hQE]
  have hQ₀ : Q*(1-Q) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,hQ₂,sub_self]
  have hP : P' = P*Q := by
    unfold Q E
    rw [coordinateInclusion_mul_transpose e he m hm]
    ext a j
    by_cases hj : m j <;> simp [P',Matrix.mul_diagonal,hj]
  have hLeft : P'*(1-K')⁻¹ = P*E*C*Eᵀ := by
    rw [hP,hPad.2,Matrix.mul_add]
    have hMain : P*Q*(E*C*Eᵀ) = P*E*C*Eᵀ := by
      calc
        _ = P*(Q*E)*C*Eᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hQE]
    rw [hMain,Matrix.mul_assoc P Q,hQ₀,Matrix.mul_zero,add_zero]
  have hRight : P'ᵀ = E*Eᵀ*Pᵀ := by
    rw [hP,Matrix.transpose_mul]
    change (E*Eᵀ)ᵀ*Pᵀ = _
    rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  have hD : Eᵀ*D*E = D' := by
    unfold E
    rw [matrix_mul_coordinateInclusion,coordinateInclusion_transpose_mul_matrix,Matrix.submatrix_submatrix]
    simp only [Function.comp_id,Function.id_comp]
    exact Matrix.submatrix_diagonal _ e he
  have hPE : P*E = A.submatrix id (v ∘ e)*H' := by
    unfold E
    rw [matrix_mul_coordinateInclusion]
    ext a j
    simp only [P,H',Matrix.submatrix_apply,Matrix.mul_diagonal,Function.comp_apply,id_eq]
  have hEP : Eᵀ*Pᵀ = H'*A.submatrix (v ∘ e) id := by
    rw [← Matrix.transpose_mul,hPE,Matrix.transpose_mul]
    have hT : H'ᵀ = H' := Matrix.diagonal_transpose _
    rw [hT]
    congr 1
    ext i j
    exact hSym j (v (e i))
  calc
    _ = (P*E)*C*(Eᵀ*D*E)*(Eᵀ*Pᵀ) := by
      rw [hLeft,hRight]
      simp only [Matrix.mul_assoc]
    _ = A.submatrix id (v ∘ e) * (H'*H) * A₀⁻¹ * (L*D') * H' *
        A.submatrix (v ∘ e) id := by
      rw [hD,hPE,hEP]
      unfold C
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hLD,hH₂,Matrix.mul_one,Matrix.mul_assoc _ H H',hH₁,Matrix.mul_one]

end LevyProbe
