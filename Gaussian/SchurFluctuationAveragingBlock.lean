module

public import Gaussian.SchurFluctuationAveragingDeletion
import Mathlib.Data.Matrix.Block

/-! An arbitrary block of sites can be removed through the inverse of its
compression of the original resolvent. -/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace LevyProbe

/-- The resolvent restricted to surviving sites changes by the Schur
correction of the deleted principal block. -/
theorem inverse_principalComplement_eq_sub_block {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A R : Matrix ι ι ℂ) (hAR : A*R = 1) (U : Finset ι) :
    let u : {a : ι // a ∈ U} → ι := Subtype.val
    let v : {a : ι // a ∉ U} → ι := Subtype.val
    IsUnit (R.submatrix u u).det →
      (A.submatrix v v)⁻¹ =
        R.submatrix v v - R.submatrix v u * (R.submatrix u u)⁻¹ * R.submatrix u v := by
  intro u v hUnit
  let K := {a : ι // a ∈ U}
  let L := {a : ι // a ∉ U}
  let e : K ⊕ L ≃ ι := Equiv.sumCompl fun a => a ∈ U
  let A' := A.submatrix e e
  let R' := R.submatrix e e
  have hmul : A' * R' = (1 : Matrix (K ⊕ L) (K ⊕ L) ℂ) := by
    unfold A' R'
    rw [Matrix.submatrix_mul_equiv,hAR]
    ext a b
    simp [Matrix.one_apply,e.injective.eq_iff]
  rw [← Matrix.fromBlocks_toBlocks A',← Matrix.fromBlocks_toBlocks R',
    Matrix.fromBlocks_multiply] at hmul
  have hblocks := hmul.trans
    (Matrix.fromBlocks_one (l := K) (m := L) (α := ℂ)).symm
  have h21 := congrArg (fun M : Matrix (K ⊕ L) (K ⊕ L) ℂ => M.toBlocks₂₁) hblocks
  have h22 := congrArg (fun M : Matrix (K ⊕ L) (K ⊕ L) ℂ => M.toBlocks₂₂) hblocks
  simp only [Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂] at h21 h22
  change A.submatrix v u * R.submatrix u u + A.submatrix v v * R.submatrix v u = 0 at h21
  change A.submatrix v u * R.submatrix u v + A.submatrix v v * R.submatrix v v = 1 at h22
  have h21' : A.submatrix v v * R.submatrix v u = -(A.submatrix v u * R.submatrix u u) := by
    exact eq_neg_of_add_eq_zero_right h21
  have h22' : A.submatrix v v * R.submatrix v v = 1 - A.submatrix v u * R.submatrix u v :=
    eq_sub_of_add_eq' h22
  apply Matrix.inv_eq_right_inv
  calc
    _ = A.submatrix v v * R.submatrix v v -
        A.submatrix v v * R.submatrix v u * (R.submatrix u u)⁻¹ * R.submatrix u v := by
      rw [Matrix.mul_sub,Matrix.mul_assoc (A.submatrix v v),Matrix.mul_assoc (A.submatrix v v)]
    _ = (1-A.submatrix v u*R.submatrix u v) -
        (-(A.submatrix v u*R.submatrix u u))*(R.submatrix u u)⁻¹*R.submatrix u v := by
      rw [h21',h22']
    _ = _ := by
      rw [Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_nonsing_inv_cancel_right _ _ hUnit]
      abel


/-- Invertibility of a complementary block of a matrix implies invertibility
of the corresponding principal block of its inverse. -/
theorem isUnit_det_inverse_principalBlock_of_complement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A R : Matrix ι ι ℂ) (hAR : A*R = 1) (U : Finset ι) :
    let u : {a : ι // a ∈ U} → ι := Subtype.val
    let v : {a : ι // a ∉ U} → ι := Subtype.val
    IsUnit (A.submatrix v v).det → IsUnit (R.submatrix u u).det := by
  intro u v hUnit
  let K := {a : ι // a ∈ U}
  let L := {a : ι // a ∉ U}
  let e : K ⊕ L ≃ ι := Equiv.sumCompl fun a => a ∈ U
  let A' := A.submatrix e e
  let R' := R.submatrix e e
  have hmul : A' * R' = (1 : Matrix (K ⊕ L) (K ⊕ L) ℂ) := by
    unfold A' R'
    rw [Matrix.submatrix_mul_equiv,hAR]
    ext a b
    simp [Matrix.one_apply,e.injective.eq_iff]
  rw [← Matrix.fromBlocks_toBlocks A',← Matrix.fromBlocks_toBlocks R',
    Matrix.fromBlocks_multiply] at hmul
  have hblocks := hmul.trans
    (Matrix.fromBlocks_one (l := K) (m := L) (α := ℂ)).symm
  have h21 := congrArg (fun M : Matrix (K ⊕ L) (K ⊕ L) ℂ => M.toBlocks₂₁) hblocks
  have h11 := congrArg (fun M : Matrix (K ⊕ L) (K ⊕ L) ℂ => M.toBlocks₁₁) hblocks
  simp only [Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₁₁] at h21 h11
  change A.submatrix v u * R.submatrix u u + A.submatrix v v * R.submatrix v u = 0 at h21
  change A.submatrix u u * R.submatrix u u + A.submatrix u v * R.submatrix v u = 1 at h11
  have h21' : A.submatrix v v * R.submatrix v u = -(A.submatrix v u * R.submatrix u u) :=
    eq_neg_of_add_eq_zero_right h21
  have h21'' : R.submatrix v u = -((A.submatrix v v)⁻¹ * A.submatrix v u * R.submatrix u u) := by
    have h := congrArg ((A.submatrix v v)⁻¹ * ·) h21'
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ hUnit,Matrix.mul_neg,← Matrix.mul_assoc] at h
    exact h
  apply Matrix.isUnit_det_of_left_inverse
    (B := A.submatrix u u - A.submatrix u v * (A.submatrix v v)⁻¹ * A.submatrix v u)
  calc
    _ = A.submatrix u u * R.submatrix u u +
      A.submatrix u v * (-((A.submatrix v v)⁻¹ * A.submatrix v u * R.submatrix u u)) := by
      rw [Matrix.sub_mul]
      simp only [Matrix.mul_neg,sub_eq_add_neg,Matrix.mul_assoc]
    _ = _ := by rw [← h21'', h11]

/-- Multiplying the principal shifted matrix by the active resolvent block
after zeroing inactive sites gives the identity. -/
private theorem shiftedMatrix_principal_mul_masked_eq_one {n : ℕ} (y : UpperEntries n)
    (U : Finset (Fin n)) (E η : ℝ) (hη : η ≠ 0) :
    let v : {a : Fin n // a ∉ U} → Fin n := Subtype.val
    (shiftedMatrix y E η).submatrix v v *
      (Matrix.of fun j k : {a : Fin n // a ∉ U} => resolventEntry (zeroSites y U) j k E η) = 1 := by
  intro v
  let x := zeroSites y U
  ext j k
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M j.val k.val)
    (shiftedMatrix_mul_resolvent x E η hη)
  change (∑ l : Fin n, shiftedMatrix x E η j l * resolventEntry x l k E η) =
    (1 : Matrix (Fin n) (Fin n) ℂ) j k at h
  have hSame (l : {a : Fin n // a ∉ U}) :
      shiftedMatrix x E η j l = shiftedMatrix y E η j l := by
    simp [x,shiftedMatrix,RingHom.mapMatrix_apply,j.property,l.property]
  have hUniv : (Finset.univ : Finset {a : Fin n // a ∉ U}) =
      (Finset.univ : Finset (Fin n)).subtype (fun a => a ∉ U) := by
    ext a
    simp
  change (∑ l : {a : Fin n // a ∉ U},
      shiftedMatrix y E η j l * resolventEntry x l k E η) =
    (1 : Matrix {a : Fin n // a ∉ U} {a : Fin n // a ∉ U} ℂ) j k
  have hEq : (1 : Matrix (Fin n) (Fin n) ℂ) j k =
      (1 : Matrix {a : Fin n // a ∉ U} {a : Fin n // a ∉ U} ℂ) j k := by
    simp [Matrix.one_apply,Subtype.ext_iff]
  simp_rw [← hSame]
  rw [hUniv,Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
    (p := fun a : Fin n => a ∉ U) (fun l => shiftedMatrix x E η j l * resolventEntry x l k E η),
    ← hEq,← h]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro l _ hl
  have hlU : l ∈ U := by simpa using hl
  have hlk : l ≠ k.val := fun e => k.property (e ▸ hlU)
  rw [resolventEntry_zeroSites_of_mem y U E η hη k hlU]
  simp [hlk]

/-- The inverse of the active principal shifted matrix is the active block of
the resolvent after zeroing the other sites. -/
theorem inverse_shiftedMatrix_principal_eq_masked {n : ℕ} (y : UpperEntries n)
    (U : Finset (Fin n)) (E η : ℝ) (hη : η ≠ 0) :
    let v : {a : Fin n // a ∉ U} → Fin n := Subtype.val
    ((shiftedMatrix y E η).submatrix v v)⁻¹ =
      Matrix.of fun j k : {a : Fin n // a ∉ U} => resolventEntry (zeroSites y U) j k E η :=
  Matrix.inv_eq_right_inv (shiftedMatrix_principal_mul_masked_eq_one y U E η hη)

/-- Every principal compression of a resolvent is invertible at nonzero height. -/
theorem isUnit_det_resolventEntry_principalBlock {n : ℕ} (y : UpperEntries n)
    (U : Finset (Fin n)) (E η : ℝ) (hη : η ≠ 0) :
    let R := Matrix.of fun j k => resolventEntry y j k E η
    let u : {a : Fin n // a ∈ U} → Fin n := Subtype.val
    IsUnit (R.submatrix u u).det :=
  isUnit_det_inverse_principalBlock_of_complement (shiftedMatrix y E η)
    (Matrix.of fun j k => resolventEntry y j k E η)
    (shiftedMatrix_mul_resolvent y E η hη) U
    (Matrix.isUnit_det_of_right_inverse (shiftedMatrix_principal_mul_masked_eq_one y U E η hη))

/-- A multiple-site deletion changes the full zero-padded resolvent by one
block correction, including the rows and columns of the deleted sites. -/
theorem resolventEntry_sub_mask_eq_block {n : ℕ} (y : UpperEntries n)
    (U : Finset (Fin n)) (E η : ℝ) (hη : η ≠ 0) :
    let R := Matrix.of fun j k => resolventEntry y j k E η
    let u : {a : Fin n // a ∈ U} → Fin n := Subtype.val
    ∀ j k,
      R j k-(if j ∈ U ∨ k ∈ U then 0 else resolventEntry (zeroSites y U) j k E η) =
        (R.submatrix id u * (R.submatrix u u)⁻¹ * R.submatrix u id) j k := by
  intro R u j k
  have hUnit : IsUnit (R.submatrix u u).det := isUnit_det_resolventEntry_principalBlock y U E η hη
  let v : {a : Fin n // a ∉ U} → Fin n := Subtype.val
  let B := R.submatrix id u * (R.submatrix u u)⁻¹ * R.submatrix u id
  have hLeft : B.submatrix u id = R.submatrix u id := by
    unfold B
    rw [Matrix.submatrix_mul _ _ u id id Function.bijective_id,
      Matrix.submatrix_mul _ _ u id id Function.bijective_id]
    change R.submatrix u u * (R.submatrix u u)⁻¹ * R.submatrix u id = _
    rw [Matrix.mul_nonsing_inv _ hUnit,Matrix.one_mul]
  have hRight : B.submatrix id u = R.submatrix id u := by
    unfold B
    rw [Matrix.submatrix_mul _ _ id id u Function.bijective_id]
    change R.submatrix id u * (R.submatrix u u)⁻¹ * R.submatrix u u = _
    exact Matrix.nonsing_inv_mul_cancel_right _ _ hUnit
  change R j k - (if j ∈ U ∨ k ∈ U then 0 else _) = B j k
  by_cases hj : j ∈ U
  · rw [ite_eq_left (Or.inl hj),sub_zero]
    exact (congrArg (fun M : Matrix {a : Fin n // a ∈ U} (Fin n) ℂ => M ⟨j,hj⟩ k) hLeft).symm
  by_cases hk : k ∈ U
  · rw [ite_eq_left (Or.inr hk),sub_zero]
    exact (congrArg (fun M : Matrix (Fin n) {a : Fin n // a ∈ U} ℂ => M j ⟨k,hk⟩) hRight).symm
  rw [ite_eq_right (not_or.mpr ⟨hj,hk⟩)]
  have hSub : B.submatrix v v =
      R.submatrix v u * (R.submatrix u u)⁻¹ * R.submatrix u v := by
    unfold B
    rw [Matrix.submatrix_mul _ _ v id v Function.bijective_id,
      Matrix.submatrix_mul _ _ v id id Function.bijective_id]
    rfl
  have hBlock := inverse_principalComplement_eq_sub_block (shiftedMatrix y E η) R
    (shiftedMatrix_mul_resolvent y E η hη) U hUnit
  change ((shiftedMatrix y E η).submatrix v v)⁻¹ = R.submatrix v v - _ at hBlock
  rw [← hSub,inverse_shiftedMatrix_principal_eq_masked y U E η hη] at hBlock
  have h := congrArg (fun M : Matrix {a : Fin n // a ∉ U} {a : Fin n // a ∉ U} ℂ =>
    M ⟨j,hj⟩ ⟨k,hk⟩) hBlock
  change resolventEntry (zeroSites y U) j k E η = R j k - B j k at h
  linear_combination -h

/-- An arbitrary set of further active deletions changes the masked Schur
coefficient by the block inverse of the original pivots. -/
theorem excludedSchurCoefficient_sub_union_eq_block {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (S U : Finset (Fin n)) (hUS : Disjoint U S) (hiU : i ∉ U)
    (E η : ℝ) (hη : η ≠ 0) :
    let A := excludedSchurCoefficient y i S E η
    let u : {a : Fin n // a ∈ U} → {a : Fin n // a ≠ i} :=
      fun j => ⟨j.val,fun e => hiU (e ▸ j.property)⟩
    IsUnit (A.submatrix u u).det ∧
      A - excludedSchurCoefficient y i (S ∪ U) E η =
        A.submatrix id u * (A.submatrix u u)⁻¹ * A.submatrix u id := by
  intro A u
  let J := {a : Fin n // a ≠ i}
  let L := {a : Fin n // a ∈ U}
  let v : J → Fin n := Subtype.val
  let f : L → Fin n := Subtype.val
  let x := zeroSites y (insert i S)
  let R : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j k => resolventEntry x j k E η
  have hX : zeroSites x U = zeroSites y (insert i (S ∪ U)) := by
    funext a
    simp only [x,zeroSites,Finset.mem_insert,Finset.mem_union]
    split <;> split <;> simp_all
  have hU (j : L) : j.val ∉ S := fun h => Finset.disjoint_left.mp hUS j.property h
  have hCol (j : J) (k : L) : A j (u k) = R j.val k.val := by
    by_cases hj : j.val ∈ S
    · have hjT : j.val ∈ insert i S := Finset.mem_insert_of_mem hj
      have hjk : j.val ≠ k.val := fun e => hU k (e ▸ hj)
      change A j (u k) = resolventEntry x j.val k.val E η
      rw [resolventEntry_zeroSites_of_mem y (insert i S) E η hη k.val hjT,
        ite_eq_right hjk]
      simp [A,excludedSchurCoefficient,hj]
    · simp [A,excludedSchurCoefficient,R,x,hj,hU k,u]
  have hRow (j : L) (k : J) : A (u j) k = R j.val k.val := by
    by_cases hk : k.val ∈ S
    · have hkT : k.val ∈ insert i S := Finset.mem_insert_of_mem hk
      have hkj : k.val ≠ j.val := fun e => hU j (e ▸ hk)
      change A (u j) k = resolventEntry x j.val k.val E η
      rw [resolventEntry_symmetric x j.val k.val E η,
        resolventEntry_zeroSites_of_mem y (insert i S) E η hη j.val hkT,
        ite_eq_right hkj]
      simp [A,excludedSchurCoefficient,hk]
    · simp [A,excludedSchurCoefficient,R,x,hk,hU j,u]
  have hCol' : A.submatrix id u = R.submatrix v f := by
    ext j k
    exact hCol j k
  have hRow' : A.submatrix u id = R.submatrix f v := by
    ext j k
    exact hRow j k
  have hB : A.submatrix u u = R.submatrix f f := by
    ext j k
    exact hCol (u j) k
  refine ⟨?_,?_⟩
  · rw [hB]
    exact isUnit_det_resolventEntry_principalBlock x U E η hη
  let D := R.submatrix id f * (R.submatrix f f)⁻¹ * R.submatrix f id
  have hD : D.submatrix v v =
      R.submatrix v f * (R.submatrix f f)⁻¹ * R.submatrix f v := by
    unfold D
    rw [Matrix.submatrix_mul _ _ v id v Function.bijective_id,
      Matrix.submatrix_mul _ _ v id id Function.bijective_id]
    rfl
  rw [hCol',hRow',hB,← hD]
  ext j k
  change A j k - excludedSchurCoefficient y i (S ∪ U) E η j k = D j.val k.val
  by_cases hj : j.val ∈ S
  · have hZero (a : L) : R j.val (f a) = 0 := by
      simpa [A,excludedSchurCoefficient,hj] using (hCol j a).symm
    have hDZ : D j.val k.val = 0 := by
      simp [D,Matrix.mul_apply,hZero]
    rw [hDZ]
    simp [A,excludedSchurCoefficient,hj,Finset.mem_union]
  by_cases hk : k.val ∈ S
  · have hZero (a : L) : R (f a) k.val = 0 := by
      simpa [A,excludedSchurCoefficient,hk] using (hRow a k).symm
    have hDZ : D j.val k.val = 0 := by
      simp [D,Matrix.mul_apply,hZero]
    rw [hDZ]
    simp [A,excludedSchurCoefficient,hk,Finset.mem_union]
  have h := resolventEntry_sub_mask_eq_block x U E η hη j.val k.val
  change _ = D j.val k.val at h
  rw [← h,hX]
  simp [A,excludedSchurCoefficient,hj,hk,Finset.mem_union,x]

end LevyProbe
