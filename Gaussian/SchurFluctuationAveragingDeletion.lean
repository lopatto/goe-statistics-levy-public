module

public import Gaussian.SchurFluctuationDeletion

/-! A further rank-one deletion after an arbitrary finite mask. -/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace LevyProbe

private theorem zeroSites_mask_union {n : ℕ} (y : UpperEntries n) (S T : Finset (Fin n)) :
    zeroSites (zeroSites y S) T = zeroSites y (S ∪ T) := by
  funext a
  unfold zeroSites
  simp only [Finset.mem_union]
  split <;> split <;> simp_all

/-- Apply an initial mask to the array and then zero-pad the corresponding
coefficients of the resolvent after a second mask. -/
theorem excludedSchurCoefficient_union_eq_mask {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (S T : Finset (Fin n)) (E η : ℝ)
    (k l : {a : Fin n // a ≠ i}) :
    excludedSchurCoefficient y i (S ∪ T) E η k l =
      if k.val ∈ S ∨ l.val ∈ S then 0
      else excludedSchurCoefficient (zeroSites y S) i T E η k l := by
  have hMask : (k.val ∈ S ∪ T ∨ l.val ∈ S ∪ T) ↔
      (k.val ∈ S ∨ l.val ∈ S) ∨ (k.val ∈ T ∨ l.val ∈ T) := by
    simp only [Finset.mem_union]
    tauto
  have hZero : zeroSites (zeroSites y S) (insert i T) =
      zeroSites y (insert i (S ∪ T)) := by
    rw [zeroSites_mask_union,Finset.union_insert]
  simp only [excludedSchurCoefficient,Matrix.of_apply,hMask,hZero]
  by_cases h : k.val ∈ S ∨ l.val ∈ S <;> simp only [h, true_or, false_or, ite_true, ite_false]

private theorem excludedSchurCoefficient_mask_base {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (S : Finset (Fin n)) (E η : ℝ) (k l : {a : Fin n // a ≠ i}) :
    excludedSchurCoefficient y i S E η k l =
      if k.val ∈ S ∨ l.val ∈ S then 0
      else excludedSchurCoefficient (zeroSites y S) i ∅ E η k l := by
  simpa only [Finset.union_empty] using excludedSchurCoefficient_union_eq_mask y i S ∅ E η k l

private theorem excludedSchurCoefficient_mask_insert {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (S : Finset (Fin n)) (j : Fin n) (E η : ℝ)
    (k l : {a : Fin n // a ≠ i}) :
    excludedSchurCoefficient y i (insert j S) E η k l =
      if k.val ∈ S ∨ l.val ∈ S then 0
      else excludedSchurCoefficient (zeroSites y S) i {j} E η k l := by
  have h := excludedSchurCoefficient_union_eq_mask y i S {j} E η k l
  rw [Finset.union_comm, Finset.singleton_union] at h
  exact h

/-- Adding an unused site to any deletion mask changes the padded coefficient
by the same rank-one formula as in the unmasked minor. -/
theorem excludedSchurCoefficient_insert_sub_eq_rankOne {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (S : Finset (Fin n)) (j : {a : Fin n // a ≠ i}) (hj : j.val ∉ S)
    (E η : ℝ) (hη : 0 < η) (k l : {a : Fin n // a ≠ i}) :
    let A := excludedSchurCoefficient y i S E η
    let B := excludedSchurCoefficient y i (insert j.val S) E η
    A k l-B k l = A k j*(A j j)⁻¹*A j l := by
  intro A B
  let A' := excludedSchurCoefficient (zeroSites y S) i ∅ E η
  let B' := excludedSchurCoefficient (zeroSites y S) i {j.val} E η
  have hA (k l : {a : Fin n // a ≠ i}) :
      A k l = if k.val ∈ S ∨ l.val ∈ S then 0 else A' k l :=
    excludedSchurCoefficient_mask_base y i S E η k l
  have hB : B k l = if k.val ∈ S ∨ l.val ∈ S then 0 else B' k l :=
    excludedSchurCoefficient_mask_insert y i S j.val E η k l
  rw [hA k l,hB,hA k j,hA j j,hA j l]
  by_cases hk : k.val ∈ S
  · simp only [hk,true_or,ite_true,sub_self,zero_mul]
  by_cases hl : l.val ∈ S
  · simp only [hl,or_true,ite_true,sub_self,mul_zero]
  simp only [hk,hl,hj,or_self,ite_false]
  exact excludedSchurCoefficient_sub_eq_rankOne (zeroSites y S) i j E η hη k l

/-- The Frobenius correction from one further deletion has the uniform
inverse-height bound after any prior mask. -/
theorem sum_norm_excludedSchurCoefficient_insert_sub_sq_le {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (S : Finset (Fin n)) (j : {a : Fin n // a ≠ i}) (E η : ℝ) (hη : 0 < η) :
    let A := excludedSchurCoefficient y i S E η
    let B := excludedSchurCoefficient y i (insert j.val S) E η
    (∑ k, ∑ l, ‖A k l-B k l‖^2) ≤ η⁻¹^2 := by
  intro A B
  let A' := excludedSchurCoefficient (zeroSites y S) i ∅ E η
  let B' := excludedSchurCoefficient (zeroSites y S) i {j.val} E η
  calc
    _ ≤ ∑ k, ∑ l, ‖A' k l-B' k l‖^2 := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro l _
      have hA : A k l = if k.val ∈ S ∨ l.val ∈ S then 0 else A' k l :=
        excludedSchurCoefficient_mask_base y i S E η k l
      have hB : B k l = if k.val ∈ S ∨ l.val ∈ S then 0 else B' k l :=
        excludedSchurCoefficient_mask_insert y i S j.val E η k l
      rw [hA,hB]
      split_ifs
      · rw [sub_self,norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
        positivity
      · exact le_rfl
    _ ≤ _ := sum_norm_excludedSchurCoefficient_sub_sq_le (zeroSites y S) i j E η hη

/-- The masked Schur fluctuation changes by the centered rank-one quadratic
form when an additional active site is deleted. -/
theorem gaussianSchurFluctuation_insert_sub_eq_centeredRankOne {n : ℕ} (y : UpperEntries n)
    (s : ℝ) (i : Fin n) (S : Finset (Fin n)) (j : {a : Fin n // a ≠ i}) (hj : j.val ∉ S)
    (E η : ℝ) (hη : 0 < η) :
    let A := excludedSchurCoefficient y i S E η
    let D := Matrix.of fun k l => A k j*(A j j)⁻¹*A j l
    gaussianSchurFluctuation y s i S E η-gaussianSchurFluctuation y s i (insert j.val S) E η =
      realRowQuadraticForm D (fun k => symmetricFill y i k) - ((s/(n : ℝ) : ℝ) : ℂ)*D.trace := by
  intro A D
  let B := excludedSchurCoefficient y i (insert j.val S) E η
  have hD : D = A-B := by
    ext k l
    exact (excludedSchurCoefficient_insert_sub_eq_rankOne y i S j hj E η hη k l).symm
  unfold gaussianSchurFluctuation
  dsimp only
  rw [hD,Matrix.trace_sub]
  simp only [realRowQuadraticForm,Matrix.sub_mulVec,dotProduct_sub]
  change (_-((s/(n : ℝ) : ℝ) : ℂ)*A.trace)-(_-((s/(n : ℝ) : ℝ) : ℂ)*B.trace) =
    (_-_)-((s/(n : ℝ) : ℝ) : ℂ)*(A.trace-B.trace)
  ring

end LevyProbe
