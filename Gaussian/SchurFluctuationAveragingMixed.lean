module

public import Gaussian.SchurFluctuationAveragingDeletion
import Gaussian.SchurWickConditioning
public import Mathlib.Analysis.Matrix.Normed

/-! Two further deletions supply an extra normalized off-diagonal factor. -/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius

namespace LevyProbe

/-- The Frobenius norm of an outer product in terms of the two column norms. -/
private theorem norm_frobenius_vecMulVec {J : Type*} [Fintype J] (p q : J → ℂ) :
    ‖vecMulVec p q‖ = Real.sqrt (∑ j, ‖p j‖^2) * Real.sqrt (∑ j, ‖q j‖^2) := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,← Real.sqrt_mul (by positivity)]
  congr 1
  simp only [Matrix.vecMulVec_apply,norm_mul,Real.rpow_two,mul_pow]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm

/-- An active column of a zero-padded Schur coefficient satisfies Ward's identity. -/
theorem sum_norm_sq_excludedSchurCoefficient_column {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (S : Finset (Fin n)) (j : {a : Fin n // a ≠ i}) (hj : j.val ∉ S)
    (E η : ℝ) (hη : 0 < η) :
    (∑ k, ‖excludedSchurCoefficient y i S E η k j‖^2) =
      (excludedSchurCoefficient y i S E η j j).im/η := by
  let T := insert i S
  let x := zeroSites y T
  have hjT : j.val ∉ T := by simpa [T,j.property] using hj
  have h k : excludedSchurCoefficient y i S E η k j = resolventEntry x j k E η := by
    by_cases hk : (k : Fin n) ∈ S
    · rw [show excludedSchurCoefficient y i S E η k j = 0 by
        simp [excludedSchurCoefficient,hk]]
      have hkT : (k : Fin n) ∈ T := Finset.mem_insert_of_mem hk
      rw [resolventEntry_symmetric x j k E η,
        resolventEntry_zeroSites_of_mem y T E η hη.ne' j hkT]
      simp [show k.val ≠ j.val from fun e => hjT (e ▸ hkT)]
    · simp [excludedSchurCoefficient,hk,hj,x,T]
      exact resolventEntry_symmetric x k j E η
  simp_rw [h]
  have hWard := resolventEntry_ward x j E η hη.ne'
  have hiT : i ∈ T := Finset.mem_insert_self _ _
  have hji : j.val ≠ i := j.property
  have hz : resolventEntry x j i E η = 0 := by
    rw [resolventEntry_symmetric x j i E η,
      resolventEntry_zeroSites_of_mem y T E η hη.ne' j hiT]
    simp [Ne.symm hji]
  have hUniv : (Finset.univ : Finset {a : Fin n // a ≠ i}) =
      (Finset.univ : Finset (Fin n)).subtype (fun a => a ≠ i) := by
    ext a
    simp
  rw [hUniv,Finset.sum_subtype_eq_sum_filter
    (s := Finset.univ) (p := fun a : Fin n => a ≠ i) (fun k => ‖resolventEntry x j k E η‖^2)]
  refine (Finset.sum_subset (Finset.filter_subset _ _) (fun k _ hk => ?_)).trans hWard
  have hki : k = i := by simpa using hk
  simp [hki,hz]

private theorem excludedSchurCoefficient_diag_ne_zero {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (S : Finset (Fin n)) (j : {a : Fin n // a ≠ i}) (hj : j.val ∉ S)
    (E η : ℝ) (hη : 0 < η) :
    excludedSchurCoefficient y i S E η j j ≠ 0 := by
  have hp := diagonalResolvent_im_pos (zeroSites y (insert i S)) j E η hη
  have hd : excludedSchurCoefficient y i S E η j j =
      diagonalResolvent (zeroSites y (insert i S)) j E η := by
    simp [excludedSchurCoefficient,diagonalResolvent,hj]
  exact fun h => (ne_of_gt hp) (by rw [← hd,h,Complex.zero_im])

/-- The mixed difference of two active deletions is an exact combination of
three outer products of the original two pivot columns. -/
theorem excludedSchurCoefficient_mixed_eq_outer {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (S : Finset (Fin n)) (j k : {a : Fin n // a ≠ i})
    (hjk : j ≠ k) (hj : j.val ∉ S) (hk : k.val ∉ S) (E η : ℝ) (hη : 0 < η) :
    let A := excludedSchurCoefficient y i S E η
    let a := A j j
    let b := A k k
    let c := A j k
    let p v := A v j
    let q v := A v k
    A - excludedSchurCoefficient y i (insert j.val S) E η -
        excludedSchurCoefficient y i (insert k.val S) E η +
        excludedSchurCoefficient y i (insert j.val (insert k.val S)) E η =
      (a*b-c^2)⁻¹ •
        (c • (vecMulVec p q + vecMulVec q p) -
          (c^2/a) • vecMulVec p p - (c^2/b) • vecMulVec q q) := by
  intro A a b c p q
  let B := excludedSchurCoefficient y i (insert k.val S) E η
  have hs (u v) : A u v = A v u := excludedSchurCoefficient_symmetric y i S E η u v
  have hsB (u v) : B u v = B v u :=
    excludedSchurCoefficient_symmetric y i (insert k.val S) E η u v
  have hb : b ≠ 0 := excludedSchurCoefficient_diag_ne_zero y i S k hk E η hη
  have ha : a ≠ 0 := excludedSchurCoefficient_diag_ne_zero y i S j hj E η hη
  have hjk' : j.val ∉ insert k.val S := by
    simpa [Finset.mem_insert,show j.val ≠ k.val from fun h => hjk (Subtype.ext h)] using hj
  have hB (u) : B u j = p u - q u*b⁻¹*c := by
    have h := excludedSchurCoefficient_insert_sub_eq_rankOne y i S k hk E η hη u j
    change A u j - B u j = A u k * (A k k)⁻¹ * A k j at h
    rw [hs k j] at h
    change B u j = A u j - A u k * (A k k)⁻¹ * A j k
    linear_combination -h
  have hBjj : B j j = a-c^2/b := by rw [hB]; unfold p q a c; ring
  have hBne : B j j ≠ 0 :=
    excludedSchurCoefficient_diag_ne_zero y i (insert k.val S) j hjk' E η hη
  have hDen : a*b-c^2 ≠ 0 := by
    intro h
    apply hBne
    rw [hBjj,sub_eq_zero]
    exact (eq_div_iff hb).2 (sub_eq_zero.mp h)
  ext u v
  have h₁ := excludedSchurCoefficient_insert_sub_eq_rankOne y i S j hj E η hη u v
  have h₂ := excludedSchurCoefficient_insert_sub_eq_rankOne y i (insert k.val S) j hjk' E η hη u v
  change A u v - _ = A u j * a⁻¹ * A j v at h₁
  change B u v - _ = B u j * (B j j)⁻¹ * B j v at h₂
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
  rw [show A u v - excludedSchurCoefficient y i (insert j.val S) E η u v - B u v +
      excludedSchurCoefficient y i (insert j.val (insert k.val S)) E η u v =
      (A u v-excludedSchurCoefficient y i (insert j.val S) E η u v)-
      (B u v-excludedSchurCoefficient y i (insert j.val (insert k.val S)) E η u v) by ring,
    h₁,h₂,hs j v,hsB j v,hB u,hB v,hBjj]
  have hA : a - c^2/b = (a*b-c^2)/b := by field_simp
  rw [hA]
  change p u*a⁻¹*p v-(p u-q u*b⁻¹*c)*((a*b-c^2)/b)⁻¹*(p v-q v*b⁻¹*c) = _
  field_simp
  ring

private theorem norm_mixed_outer_le {J : Type*} [Fintype J] (p q : J → ℂ)
    {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {η θ : ℝ} (hη : 0 < η)
    (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1/2)
    (hc : ‖c‖ ≤ θ*Real.sqrt (‖a‖*‖b‖))
    (hp : (∑ j, ‖p j‖^2) ≤ ‖a‖/η) (hq : (∑ j, ‖q j‖^2) ≤ ‖b‖/η) :
    ‖(a*b-c^2)⁻¹ • (c • (vecMulVec p q + vecMulVec q p) -
          (c^2/a) • vecMulVec p p - (c^2/b) • vecMulVec q q)‖ ≤ 4*θ/η := by
  let F := ‖a‖*‖b‖
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb' : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hF : 0 < F := mul_pos ha' hb'
  have hc₂ : ‖c‖^2 ≤ θ^2*F := by
    have h := pow_le_pow_left₀ (norm_nonneg c) hc 2
    rwa [mul_pow,Real.sq_sqrt hF.le] at h
  have hD : F*(1-θ^2) ≤ ‖a*b-c^2‖ := by
    have ht := norm_add_le (a*b-c^2) (c^2)
    rw [sub_add_cancel,norm_mul,norm_pow] at ht
    change F ≤ ‖a*b-c^2‖+‖c‖^2 at ht
    nlinarith only [ht,hc₂]
  have hs : 0 < 1-θ^2 := by nlinarith only [hθ,hθ₁]
  have hD₀ : 0 < ‖a*b-c^2‖ := (mul_pos hF hs).trans_le hD
  have hSqrt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      Real.sqrt (x/η)*Real.sqrt (y/η) = Real.sqrt (x*y)/η := by
    rw [Real.sqrt_div hx,Real.sqrt_div hy,div_mul_div_comm,← Real.sqrt_mul hx,
      Real.mul_self_sqrt hη.le]
  have hPQ : ‖vecMulVec p q‖ ≤ Real.sqrt F/η := by
    rw [norm_frobenius_vecMulVec,← hSqrt _ _ ha'.le hb'.le]
    exact mul_le_mul (Real.sqrt_le_sqrt hp) (Real.sqrt_le_sqrt hq) (by positivity) (by positivity)
  have hQP : ‖vecMulVec q p‖ ≤ Real.sqrt F/η := by
    rw [norm_frobenius_vecMulVec,mul_comm,← hSqrt _ _ ha'.le hb'.le]
    exact mul_le_mul (Real.sqrt_le_sqrt hp) (Real.sqrt_le_sqrt hq) (by positivity) (by positivity)
  have hCross : ‖c • (vecMulVec p q + vecMulVec q p)‖ ≤ 2*θ*F/η := by
    have h := (norm_add_le (vecMulVec p q) (vecMulVec q p)).trans (add_le_add hPQ hQP)
    rw [norm_smul]
    calc
      _ ≤ (θ*Real.sqrt F)*(Real.sqrt F/η+Real.sqrt F/η) :=
        mul_le_mul hc h (norm_nonneg _) (by positivity)
      _ = _ := by rw [show (θ*Real.sqrt F)*(Real.sqrt F/η+Real.sqrt F/η) =
          2*θ*(Real.sqrt F)^2/η by ring,Real.sq_sqrt hF.le]
  have hDiagonal (d : ℂ) (hd : 0 < ‖d‖) (r : J → ℂ)
      (hr : (∑ j, ‖r j‖^2) ≤ ‖d‖/η) :
      ‖(c^2/d) • vecMulVec r r‖ ≤ θ^2*F/η := by
    rw [norm_smul,norm_div,norm_pow,norm_frobenius_vecMulVec,← mul_assoc,
      mul_assoc (‖c‖^2/‖d‖),Real.mul_self_sqrt (by positivity)]
    calc
      _ ≤ (‖c‖^2/‖d‖)*(‖d‖/η) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = ‖c‖^2/η := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hc₂ hη.le
  have hNum :
      ‖c • (vecMulVec p q + vecMulVec q p) -
          (c^2/a) • vecMulVec p p - (c^2/b) • vecMulVec q q‖ ≤ F*(2*θ+2*θ^2)/η := by
    refine (norm_sub_le _ _).trans ((add_le_add
      ((norm_sub_le _ _).trans (add_le_add hCross (hDiagonal a ha' p hp)))
      (hDiagonal b hb' q hq)).trans_eq ?_)
    ring
  rw [norm_smul,norm_inv,← div_eq_inv_mul]
  apply (div_le_iff₀ hD₀).2
  have hR : 2*θ+2*θ^2 ≤ (4*θ)*(1-θ^2) := by
    have h := mul_nonneg (show 0 ≤ 2*θ*(1+θ) by positivity)
      (show 0 ≤ 1-2*θ by linarith only [hθ₁])
    nlinarith only [h]
  calc
    _ ≤ F*(2*θ+2*θ^2)/η := hNum
    _ ≤ F*((4*θ)*(1-θ^2))/η :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR hF.le) hη.le
    _ = (4*θ/η)*(F*(1-θ^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)

/-- The mixed difference of two deletions gains the normalized off-diagonal
correlation of the two pivots beyond the uniform inverse-height estimate. -/
theorem norm_excludedSchurCoefficient_mixed_le {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (S : Finset (Fin n)) (j k : {a : Fin n // a ≠ i})
    (hjk : j ≠ k) (hj : j.val ∉ S) (hk : k.val ∉ S) (E η : ℝ) (hη : 0 < η)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1/2) :
    let A := excludedSchurCoefficient y i S E η
    ‖A j k‖ ≤ θ*Real.sqrt (‖A j j‖*‖A k k‖) →
    ‖A - excludedSchurCoefficient y i (insert j.val S) E η -
        excludedSchurCoefficient y i (insert k.val S) E η +
        excludedSchurCoefficient y i (insert j.val (insert k.val S)) E η‖ ≤ 4*θ/η := by
  intro A hc
  rw [excludedSchurCoefficient_mixed_eq_outer y i S j k hjk hj hk E η hη]
  apply norm_mixed_outer_le _ _
    (excludedSchurCoefficient_diag_ne_zero y i S j hj E η hη)
    (excludedSchurCoefficient_diag_ne_zero y i S k hk E η hη) hη hθ hθ₁ hc
  · rw [sum_norm_sq_excludedSchurCoefficient_column y i S j hj E η hη]
    exact div_le_div_of_nonneg_right (Complex.im_le_norm _) hη.le
  · rw [sum_norm_sq_excludedSchurCoefficient_column y i S k hk E η hη]
    exact div_le_div_of_nonneg_right (Complex.im_le_norm _) hη.le

end LevyProbe
