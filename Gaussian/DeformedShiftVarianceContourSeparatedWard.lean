module

public import Gaussian.DeformedShiftVarianceContourBounds

/-! Separation gives an integrable far decay using only the regularity of
the imaginary initial trace. -/

@[expose] public section
noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- The raw pole above the real part of the characteristic point, with
height chosen as its separation scale. -/
def deformedShiftVarianceContourRaisedPole {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (z : ℂ) (k : ℝ) (j : Fin n) : ℂ :=
  inversePole (eigenvalue u) (((deformedShiftSubordinatePoint u t z).re:ℂ)+(k:ℂ)*Complex.I) j

private theorem norm_inv_sub_le_raised_mul_three (a : ℝ) (w : ℂ) {k : ℝ}
    (hk : 0 < k) (hSep : k/2 ≤ ‖(a:ℂ)-w‖) :
    ‖((a:ℂ)-w)⁻¹‖ ≤ 3*‖((a:ℂ)-((w.re:ℂ)+(k:ℂ)*Complex.I))⁻¹‖ := by
  let d := ‖(a:ℂ)-w‖
  let v := (a:ℂ)-((w.re:ℂ)+(k:ℂ)*Complex.I)
  have hd : 0 < d := (half_pos hk).trans_le hSep
  have hv : 0 < ‖v‖ := by
    have hIm : |v.im| = k := by simp [v,Complex.mul_im,abs_of_pos hk]
    exact (show 0 < |v.im| from hIm.symm ▸ hk).trans_le (Complex.abs_im_le_norm _)
  have hS : ‖v‖^2 ≤ (3*d)^2 := by
    have hr : (a-w.re)^2 ≤ d^2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm ((a:ℂ)-w)) 2
      simpa only [Complex.sub_re,Complex.ofReal_re,sq_abs,d] using h
    have hk' : k^2 ≤ (2*d)^2 := pow_le_pow_left₀ hk.le (by linarith) 2
    rw [Complex.sq_norm,Complex.normSq_apply]
    have hReEq : v.re = a-w.re := by simp [v,Complex.mul_re]
    have hImEq : v.im = -k := by simp [v,Complex.mul_im]
    rw [hReEq,hImEq]
    nlinarith only [hr,hk',sq_nonneg d]
  have hV := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 3*d)).mp hS
  change ‖((a:ℂ)-w)⁻¹‖ ≤ 3*‖v⁻¹‖
  rw [norm_inv,norm_inv,← one_div d,← div_eq_mul_inv]
  apply (div_le_div_iff₀ hd hv).mpr
  simpa only [one_mul] using hV

private theorem norm_inversePole_product_le_raised (a : ℝ) (z w : ℂ)
    {k : ℝ} (hk : 0 < k) (hSep : k ≤ ‖z-w‖) :
    ‖((a:ℂ)-z)⁻¹‖*‖((a:ℂ)-w)⁻¹‖ ≤
      3*(‖((a:ℂ)-((z.re:ℂ)+(k:ℂ)*Complex.I))⁻¹‖*‖((a:ℂ)-w)⁻¹‖ +
        ‖((a:ℂ)-z)⁻¹‖*‖((a:ℂ)-((w.re:ℂ)+(k:ℂ)*Complex.I))⁻¹‖) := by
  have hT : k ≤ ‖(a:ℂ)-z‖+‖(a:ℂ)-w‖ := by
    refine hSep.trans ?_
    have h := norm_sub_le ((a:ℂ)-w) ((a:ℂ)-z)
    rw [show (a:ℂ)-w-((a:ℂ)-z) = z-w by ring,add_comm] at h
    exact h
  by_cases hZ : k/2 ≤ ‖(a:ℂ)-z‖
  · have h := norm_inv_sub_le_raised_mul_three a z hk hZ
    have hh := mul_le_mul_of_nonneg_right h (norm_nonneg (((a:ℂ)-w)⁻¹))
    rw [mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num))
  · have hW : k/2 ≤ ‖(a:ℂ)-w‖ := by linarith
    have h := norm_inv_sub_le_raised_mul_three a w hk hW
    have hh := mul_le_mul_of_nonneg_left h (norm_nonneg (((a:ℂ)-z)⁻¹))
    rw [mul_left_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by norm_num))

private theorem normalized_sum_mul_le_sqrt {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    (n:ℝ)⁻¹*(∑ j, a j*b j) ≤
      Real.sqrt (((n:ℝ)⁻¹*∑ j, (a j)^2)*((n:ℝ)⁻¹*∑ j, (b j)^2)) := by
  let N := (n:ℝ)⁻¹
  have hN : 0 ≤ N := by unfold N; positivity
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) a b
  have hP : 0 ≤ (N*∑ j, (a j)^2)*(N*∑ j, (b j)^2) := by positivity
  have hL : 0 ≤ N*(∑ j, a j*b j) :=
    mul_nonneg hN (Finset.sum_nonneg (fun j _ => mul_nonneg (ha j) (hb j)))
  apply (sq_le_sq₀ hL (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hP,mul_pow]
  change N^2*(∑ j, a j*b j)^2 ≤ (N*∑ j, (a j)^2)*(N*∑ j, (b j)^2)
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq (by ring)

theorem norm_deformedShiftSubordinateProductTrace_separatedWard_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t k M : ℝ} (ht : 0 < t) (hk : 0 < k)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0)
    (hSep : k ≤ ‖deformedShiftSubordinatePoint u t z - deformedShiftSubordinatePoint u t w‖)
    (hRawZ : (n:ℝ)⁻¹*(∑ j, ‖deformedShiftVarianceContourRaisedPole u t z k j‖^2) ≤ M/k)
    (hRawW : (n:ℝ)⁻¹*(∑ j, ‖deformedShiftVarianceContourRaisedPole u t w k j‖^2) ≤ M/k) :
    ‖deformedShiftSubordinateProductTrace u t z w‖ ≤ 6*Real.sqrt (M/(k*t)) := by
  let N := (n:ℝ)⁻¹
  let a (j : Fin n) := ‖deformedShiftSubordinatePole u t z j‖
  let b (j : Fin n) := ‖deformedShiftSubordinatePole u t w j‖
  let A (j : Fin n) := ‖deformedShiftVarianceContourRaisedPole u t z k j‖
  let B (j : Fin n) := ‖deformedShiftVarianceContourRaisedPole u t w k j‖
  have hN : 0 ≤ N := by unfold N; positivity
  have hRatio : M/(k*t) = (M/k)*t⁻¹ := by field_simp [hk.ne',ht.ne']
  have htN : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.le
  have hW (v : ℂ) (hv : v.im ≠ 0) :
      N*(∑ j, ‖deformedShiftSubordinatePole u t v j‖^2) ≤ t⁻¹ := by
    rw [← one_div t]
    apply (le_div_iff₀ ht).mpr
    have h := (deformedShiftSubordinatePole_ward_lt_one hn u ht hv).le
    simpa [N,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h
  have hPair (j : Fin n) : a j*b j ≤ 3*(A j*b j+a j*B j) :=
    norm_inversePole_product_le_raised (eigenvalue u j) _ _ hk hSep
  have hAZ : 0 ≤ M/k := (by positivity : 0 ≤ N*(∑ j, (A j)^2)).trans hRawZ
  have hAW : N*(∑ j, A j*b j) ≤ Real.sqrt (M/(k*t)) := by
    refine (normalized_sum_mul_le_sqrt hn A b (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans ?_
    apply Real.sqrt_le_sqrt
    rw [hRatio]
    exact mul_le_mul hRawZ (hW w hw) (by positivity) hAZ
  have haB : N*(∑ j, a j*B j) ≤ Real.sqrt (M/(k*t)) := by
    refine (normalized_sum_mul_le_sqrt hn a B (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans ?_
    apply Real.sqrt_le_sqrt
    rw [hRatio,mul_comm (M/k)]
    exact mul_le_mul (hW z hz) hRawW (by positivity) htN
  rw [deformedShiftSubordinateProductTrace,norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ N*(∑ j, a j*b j) := mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans_eq (by simp [a,b])) hN
    _ ≤ N*(∑ j, 3*(A j*b j+a j*B j)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hPair j) hN
    _ = 3*(N*(∑ j, A j*b j)+N*(∑ j, a j*B j)) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
      ring
    _ ≤ _ := by linarith

end LevyProbe
