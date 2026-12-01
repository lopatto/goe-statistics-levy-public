module

public import Gaussian.DeformedShiftExpectedDenominatorAverage

/-! The reciprocal expected denominators retain the full spectral height
in the Ward sum used to integrate the T1 powers. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- The reference Ward identity with the deformation time canceled. -/
theorem deformedShift_referenceDenominator_heightWard_eq {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0) :
    let m := deformedFreeStieltjesComplex u t z
    let b (j : Fin n) := z-(symmetricFill u j j : ℂ)+(t : ℂ)*m
    (∑ j, ‖(b j)⁻¹‖^2)/(n : ℝ) = |m.im|/(|z.im|+t*|m.im|) := by
  intro m b
  apply mul_left_cancel₀ ht.ne'
  have h := deformedShift_referenceDenominator_ward_eq hn u hu ht.le hz
  change (t/(n : ℝ))*(∑ j, ‖(b j)⁻¹‖^2) = t*|m.im|/(|z.im|+t*|m.im|) at h
  rw [← mul_div_assoc,← mul_div_assoc]
  exact (by ring : t*(∑ j, ‖(b j)⁻¹‖^2)/(n : ℝ) = (t/(n : ℝ))*(∑ j, ‖(b j)⁻¹‖^2)).trans h

/-- The height and time both stabilize all expected reciprocal powers
in the original LSY Schur expansion. -/
theorem deformedShift_expectedDenominator_heightWard_pow_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0)
    {c M K : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (hFree : c ≤ |(deformedFreeStieltjesComplex u t z).im|)
    (hM : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ y ∈ G, ∀ j : Fin n,
      ‖normalizedMinorResolventTrace y j z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
        K/((n : ℝ)*|z.im|)) (k : ℕ) :
    let μ := gaussianFrom u t
    let A (j : Fin n) := ∫ w, deformedShiftSchurDenominator w j z.re z.im ∂μ
    let q := K/((n : ℝ)*|z.im|)+2/|z.im| *μ.real Gᶜ
    q ≤ c/2 →
      (∑ j, ‖(A j)⁻¹‖^(k+2))/(n : ℝ) ≤ 4*M/(|z.im|+t*c/2)^(k+1) := by
  intro μ A q hq
  let m := deformedFreeStieltjesComplex u t z
  let b (j : Fin n) := z-(symmetricFill u j j : ℂ)+(t : ℂ)*m
  let a := |z.im|
  let L := a+t*c/2
  let T := a+t*|m.im|
  have ha : 0 < a := abs_pos.mpr hz
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL : 0 < L := by unfold L; positivity
  have hLT : L ≤ T := by
    unfold L T
    have h := mul_le_mul_of_nonneg_left hFree ht.le
    nlinarith only [h,mul_nonneg ht.le hc.le]
  have hT : 0 < T := hL.trans_le hLT
  have hB (j : Fin n) : T ≤ ‖b j‖ := by
    have h := Complex.abs_im_le_norm (b j)
    change |(z-(symmetricFill u j j : ℂ)+(t : ℂ)*m).im| ≤ _ at h
    rwa [abs_im_deformedShift_referenceDenominator hn u j ht.le hz] at h
  have hC (j : Fin n) : ‖A j-b j‖ ≤ t*c/2 := by
    refine (norm_integral_deformedShiftSchurDenominator_sub_freeStieltjes_le u hu j ht.le hz hK hG
      (fun w hw => hLocal w hw j)).trans ?_
    exact (mul_le_mul_of_nonneg_left hq ht.le).trans_eq (by ring)
  have hAL (j : Fin n) : L ≤ ‖A j‖ :=
    abs_height_add_half_densityTime_le_norm_of_deformedShift_reference_close u j ht.le hz hFree (hC j)
  have hComp (j : Fin n) : ‖(A j)⁻¹‖ ≤ 2*‖(b j)⁻¹‖ := by
    have hSize : t*c ≤ T := by
      unfold T
      exact (mul_le_mul_of_nonneg_left hFree ht.le).trans (le_add_of_nonneg_left ha.le)
    have h := norm_sub_norm_le (b j) (A j)
    rw [norm_sub_rev] at h
    have hHalf : ‖b j‖/2 ≤ ‖A j‖ := by linarith only [h,hC j,hSize,hB j]
    rw [norm_inv,norm_inv]
    exact (inv_anti₀ (half_pos (hT.trans_le (hB j))) hHalf).trans_eq (by ring)
  have hS : (∑ j, ‖(A j)⁻¹‖^2)/(n : ℝ) ≤ 4*M/L := by
    calc
      _ ≤ (∑ j, (2*‖(b j)⁻¹‖)^2)/(n : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hComp j) 2) hN.le
      _ = 4*((∑ j, ‖(b j)⁻¹‖^2)/(n : ℝ)) := by
        simp_rw [mul_pow,← Finset.mul_sum]
        ring
      _ = 4*(|m.im|/T) := by rw [deformedShift_referenceDenominator_heightWard_eq hn u hu ht hz]
      _ ≤ _ := (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hM hT.le).trans
        (div_le_div_of_nonneg_left ((abs_nonneg _).trans hM) hL hLT)) (by norm_num)).trans_eq (by ring)
  have hKP (j : Fin n) : ‖(A j)⁻¹‖^k ≤ (L⁻¹)^k := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_inv]
    exact inv_anti₀ hL (hAL j)
  calc
    _ ≤ (∑ j, (L⁻¹)^k*‖(A j)⁻¹‖^2)/(n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hN.le
      exact Finset.sum_le_sum fun j _ => by
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right (hKP j) (sq_nonneg _)
    _ = (L⁻¹)^k*((∑ j, ‖(A j)⁻¹‖^2)/(n : ℝ)) := by rw [← Finset.mul_sum,mul_div_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq (by
      change (L⁻¹)^k*(4*M/L) = 4*M/L^(k+1)
      rw [pow_succ,inv_pow]
      ring)

end LevyProbe
