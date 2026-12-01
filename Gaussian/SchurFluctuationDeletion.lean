module

public import Gaussian.SchurFluctuation

/-! The rank-one resolvent change from a second deletion. -/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace LevyProbe

/-- The zero-padded Schur coefficient after the second deletion differs by the
exact leave-one-out rank-one term, including the newly deleted row and column. -/
theorem excludedSchurCoefficient_sub_eq_rankOne {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (j : {a : Fin n // a ≠ i}) (E η : ℝ) (hη : 0 < η)
    (k l : {a : Fin n // a ≠ i}) :
    let A := excludedSchurCoefficient y i ∅ E η
    let B := excludedSchurCoefficient y i {j.val} E η
    A k l-B k l = A k j*(A j j)⁻¹*A j l := by
  intro A B
  let x := zeroSites y {i}
  have hA (a b : {a : Fin n // a ≠ i}) : A a b = resolventEntry x a b E η := by
    unfold A
    rw [excludedSchurCoefficient_empty y i E η hη.ne']
    exact minorResolvent_apply_eq_padded y i a b E η hη.ne'
  have hNonzero : A j j ≠ 0 := by
    rw [hA]
    intro h
    have hp := diagonalResolvent_im_pos x j E η hη
    simp [diagonalResolvent,h] at hp
  by_cases hk : k.val = j.val
  · have hk' : k = j := Subtype.ext hk
    subst k
    have hB : B j l = 0 := by simp [B,excludedSchurCoefficient]
    rw [hB,sub_zero,mul_inv_cancel₀ hNonzero,one_mul]
  by_cases hl : l.val = j.val
  · have hl' : l = j := Subtype.ext hl
    subst l
    have hB : B k j = 0 := by simp [B,excludedSchurCoefficient]
    rw [hB,sub_zero,mul_assoc,inv_mul_cancel₀ hNonzero,mul_one]
  let k' : {a : Fin n // a ≠ j.val} := ⟨k.val,hk⟩
  let l' : {a : Fin n // a ≠ j.val} := ⟨l.val,hl⟩
  have hB : B k l = minorResolvent x j E η k' l' := by
    unfold B
    simp only [excludedSchurCoefficient,Matrix.of_apply,Finset.mem_singleton,hk,hl,or_self,ite_false]
    rw [minorResolvent_apply_eq_padded x j k' l' E η hη.ne']
    have hS : insert j.val ({i} : Finset (Fin n)) = insert i {j.val} := by
      ext a
      simp [or_comm]
    have hZ : zeroSites x {j.val} = zeroSites y (insert i {j.val}) := by
      unfold x
      rw [zeroSites_singleton_after,hS]
    exact (congrArg (fun z => resolventEntry z k.val l.val E η) hZ).symm
  rw [hB,minorResolvent_apply_eq_sub x j k' l' E η hη,
    hA k l,hA k j,hA j j,hA j l,diagonalResolvent]
  dsimp only [k',l']
  ring

/-- The correction matrix has Frobenius norm at most the inverse height.
The bound is uniform over all deterministic real-symmetric matrices. -/
theorem sum_norm_excludedSchurCoefficient_sub_sq_le {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (j : {a : Fin n // a ≠ i}) (E η : ℝ) (hη : 0 < η) :
    let A := excludedSchurCoefficient y i ∅ E η
    let B := excludedSchurCoefficient y i {j.val} E η
    (∑ k, ∑ l, ‖A k l-B k l‖^2) ≤ η⁻¹^2 := by
  intro A B
  let d := ‖A j j‖
  let m := (A j j).im
  let x := zeroSites y {i}
  have hEq (k l : {a : Fin n // a ≠ i}) : A k l = minorResolvent y i E η k l := by
    unfold A
    rw [excludedSchurCoefficient_empty y i E η hη.ne']
  have hDiag : A j j = diagonalResolvent x j E η := by
    rw [hEq,minorResolvent_apply_eq_padded y i j j E η hη.ne']
    rfl
  have hm : 0 < m := by unfold m; rw [hDiag]; exact diagonalResolvent_im_pos x j E η hη
  have hmd : m ≤ d := Complex.im_le_norm _
  have hd : 0 < d := hm.trans_le hmd
  have hSym (k : {a : Fin n // a ≠ i}) : A k j = A j k := by
    rw [hEq k j,hEq j k,minorResolvent_apply_eq_padded y i k j E η hη.ne',
      minorResolvent_apply_eq_padded y i j k E η hη.ne']
    exact resolventEntry_symmetric x k j E η
  have hWard : (∑ k, ‖A j k‖^2) = m/η := by
    unfold m
    simp_rw [hEq]
    exact minorResolvent_ward y i j E η hη.ne'
  have hRank (k l : {a : Fin n // a ≠ i}) :
      ‖A k l-B k l‖^2 = ‖A j k‖^2*(‖A j l‖^2*d⁻¹^2) := by
    have h := excludedSchurCoefficient_sub_eq_rankOne y i j E η hη k l
    change A k l-B k l = A k j*(A j j)⁻¹*A j l at h
    rw [h,hSym,norm_mul,norm_mul,norm_inv,mul_pow,mul_pow]
    unfold d
    ring
  simp_rw [hRank,← Finset.mul_sum,← Finset.sum_mul,hWard]
  have hR : m/d ≤ 1 := (div_le_one hd).2 hmd
  calc
    _ = (m/d)^2*(η⁻¹)^2 := by ring
    _ ≤ 1*(η⁻¹)^2 := by
      have h := pow_le_pow_left₀ (div_nonneg hm.le hd.le) hR 2
      rw [one_pow] at h
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := one_mul _

/-- The two Schur fluctuations differ by the centered quadratic form on
the same rank-one coefficient, with the variance time unchanged. -/
theorem gaussianSchurFluctuation_sub_eq_centeredRankOne {n : ℕ} (y : UpperEntries n)
    (s : ℝ) (i : Fin n) (j : {a : Fin n // a ≠ i}) (E η : ℝ) (hη : 0 < η) :
    let A := excludedSchurCoefficient y i ∅ E η
    let D := Matrix.of fun k l => A k j*(A j j)⁻¹*A j l
    gaussianSchurFluctuation y s i ∅ E η-gaussianSchurFluctuation y s i {j.val} E η =
      realRowQuadraticForm D (fun k => symmetricFill y i k) - ((s/(n : ℝ) : ℝ) : ℂ)*D.trace := by
  intro A D
  let B := excludedSchurCoefficient y i {j.val} E η
  have hD : D = A-B := by
    ext k l
    exact (excludedSchurCoefficient_sub_eq_rankOne y i j E η hη k l).symm
  unfold gaussianSchurFluctuation
  dsimp only
  rw [hD,Matrix.trace_sub]
  simp only [realRowQuadraticForm,Matrix.sub_mulVec,dotProduct_sub]
  change (_-((s/(n : ℝ) : ℝ) : ℂ)*A.trace)-(_-((s/(n : ℝ) : ℝ) : ℂ)*B.trace) =
    (_-_)-((s/(n : ℝ) : ℝ) : ℂ)*(A.trace-B.trace)
  ring


end LevyProbe
