module

public import Gaussian.SchurFluctuationAveragingFrobeniusSandwich
public import Gaussian.SchurFluctuationAveragingGeometric
public import Gaussian.SchurFluctuationAveragingMatrixPaths

/-! Alternating masked inverse sandwiches cancel their short geometric terms. -/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace LevyProbe

section Operator

open scoped Matrix.Norms.Operator NNReal

private theorem inverse_geometric_entry_le_of_row_sums {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    (K : Matrix I I ℂ) {q : ℝ} (hq : 0 ≤ q) (hqhalf : q ≤ 1/2)
    (hUnit : IsUnit (1-K).det)
    (hRows : ∀ i, (∑ j, ‖K i j‖) ≤ q) (r : ℕ) (i j : I) :
    ‖((1-K)⁻¹ - ∑ k ∈ Finset.range r, K^k) i j‖ ≤ 2*q^r := by
  have hK : ‖K‖ ≤ q := by
    let q' := q.toNNReal
    have hq' : (q' : ℝ) = q := Real.coe_toNNReal q hq
    rw [linfty_opNorm_def,← hq']
    apply NNReal.coe_le_coe.mpr
    apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    simpa only [NNReal.coe_sum,coe_nnNorm,hq'] using hRows i
  exact (norm_apply_le_linfty_opNorm _ i j).trans
    ((norm_matrix_inv_one_sub_sub_geometric_le K hUnit (hK.trans hqhalf) r).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg K) hK r) (by norm_num)))

end Operator

private theorem mul_mul_diagonal_transpose_apply {J I : Type*}
    [Fintype I] [DecidableEq I]
    (P : Matrix J I ℂ) (M : Matrix I I ℂ) (d : I → ℂ) (a b : J) :
    (P*M*diagonal d*Pᵀ) a b = ∑ i, P a i*(M *ᵥ (fun j => d j * P b j)) i := by
  rw [show P*M*diagonal d*Pᵀ = P*(M*(diagonal d*Pᵀ)) by
    simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Matrix.mul_apply,Matrix.mulVec,dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diagonal_mul,Matrix.transpose_apply]

private theorem sum_powerset_sign_smul_geometric_sandwich_eq_zero
    {ι J : Type*} [DecidableEq ι] (T : Finset ι)
    (P : Matrix J T ℂ) (d : T → ℂ) (K : Matrix T T ℂ) :
    let K' (U : Finset ι) := Matrix.of fun j l : T => if j.val ∈ U ∧ l.val ∈ U then K j l else 0
    let P' (U : Finset ι) := Matrix.of fun a : J => fun j : T => if j.val ∈ U then P a j else 0
    (∑ U ∈ T.powerset, (-1 : ℂ)^U.card •
      (P' U * (∑ k ∈ Finset.range (T.card-1), (K' U)^k) * diagonal d * (P' U)ᵀ)) = 0 := by
  classical
  intro K' P'
  have hPow (k : ℕ) (hk : k ∈ Finset.range (T.card-1)) :
      (∑ U ∈ T.powerset, (-1 : ℂ)^U.card •
        (P' U * (K' U)^k * diagonal d * (P' U)ᵀ)) = 0 := by
    ext a b
    have hRight (U : Finset ι) :
        (fun j : T => d j * P' U b j) = fun j => if j.val ∈ U then d j * P b j else 0 := by
      funext j
      by_cases hj : j.val ∈ U <;> simp [P',hj]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply,
      mul_mul_diagonal_transpose_apply]
    simp_rw [hRight]
    exact sum_powerset_sign_mul_masked_matrix_power_eq_zero T k
      (by have := Finset.mem_range.mp hk; omega) K (P a) (fun j => d j * P b j)
  simp_rw [Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero hPow

open scoped Matrix.Norms.Frobenius

/-- On a nonempty set of sites, the alternating sum of masked inverse
sandwiches starts at geometric degree one less than the number of sites.
The row-sum bound controls the remaining terms, and the column bounds
convert those terms to Frobenius norm. -/
theorem norm_alternating_masked_inverse_sandwich_le {ι J : Type*}
    [DecidableEq ι] [Fintype J] (T : Finset ι) (hT : T.Nonempty)
    (P : Matrix J T ℂ) (d : T → ℂ) (K : Matrix T T ℂ)
    {q C : ℝ} (hq : 0 ≤ q) (hqhalf : q ≤ 1/2) (hC : 0 ≤ C)
    (hd : ∀ j, ‖d j‖ ≤ 1)
    (hCol : ∀ j, Real.sqrt (∑ a, ‖P a j‖^2) ≤ C) :
    let K' (U : Finset ι) := Matrix.of fun j l : T => if j.val ∈ U ∧ l.val ∈ U then K j l else 0
    let P' (U : Finset ι) := Matrix.of fun a : J => fun j : T => if j.val ∈ U then P a j else 0
    (∀ U ∈ T.powerset, IsUnit (1-K' U).det) →
    (∀ U ∈ T.powerset, ∀ j, (∑ l, ‖K' U j l‖) ≤ q) →
    ‖∑ U ∈ T.powerset, (-1 : ℂ)^U.card •
      (P' U * (1-K' U)⁻¹ * diagonal d * (P' U)ᵀ)‖ ≤
        2^(T.card+1)*(T.card : ℝ)^2*q^(T.card-1)*C^2 := by
  classical
  intro K' P' hUnit hRows
  let _ : Nonempty T := hT.coe_sort
  let G (U : Finset ι) := ∑ k ∈ Finset.range (T.card-1), (K' U)^k
  let R (U : Finset ι) := (1-K' U)⁻¹-G U
  let S (U : Finset ι) (M : Matrix T T ℂ) := P' U*M*diagonal d*(P' U)ᵀ
  have hSplit (U : Finset ι) : S U ((1-K' U)⁻¹) = S U (R U) + S U (G U) := by
    simp only [S,R,Matrix.mul_sub,Matrix.sub_mul,sub_add_cancel]
  have hZero : (∑ U ∈ T.powerset, (-1 : ℂ)^U.card • S U (G U)) = 0 :=
    sum_powerset_sign_smul_geometric_sandwich_eq_zero T P d K
  have hR (U : Finset ι) (hU : U ∈ T.powerset) (i j : T) :
      ‖(R U*diagonal d) i j‖ ≤ 2*q^(T.card-1) := by
    rw [Matrix.mul_diagonal,norm_mul]
    have hTail := inverse_geometric_entry_le_of_row_sums (K' U) hq hqhalf
      (hUnit U hU) (hRows U hU) (T.card-1) i j
    exact (mul_le_mul_of_nonneg_left (hd j) (norm_nonneg _)).trans
      (by simpa only [mul_one,R,G] using hTail)
  have hCol' (U : Finset ι) (j : T) : Real.sqrt (∑ a, ‖P' U a j‖^2) ≤ C := by
    by_cases hj : j.val ∈ U
    · simpa [P',hj] using hCol j
    · simp [P',hj,hC]
  change ‖∑ U ∈ T.powerset, (-1 : ℂ)^U.card • S U ((1-K' U)⁻¹)‖ ≤ _
  calc
    _ = ‖∑ U ∈ T.powerset, (-1 : ℂ)^U.card • S U (R U)‖ := by
      simp_rw [hSplit,smul_add,Finset.sum_add_distrib,hZero,add_zero]
    _ ≤ ∑ U ∈ T.powerset, ‖(-1 : ℂ)^U.card • S U (R U)‖ := norm_sum_le _ _
    _ ≤ ∑ _U ∈ T.powerset, (T.card : ℝ)^2*(2*q^(T.card-1))*C^2 := by
      apply Finset.sum_le_sum
      intro U hU
      rw [norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      simpa only [S,Matrix.mul_assoc,Fintype.card_coe,Finset.coe_sort_coe] using
        norm_frobenius_mul_mul_transpose_le_of_column_bounds (P' U) (R U*diagonal d) hC
          (show 0 ≤ 2*q^(T.card-1) by positivity) (hCol' U) (hR U hU)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      rw [pow_succ (2 : ℝ)]
      ring

end LevyProbe
