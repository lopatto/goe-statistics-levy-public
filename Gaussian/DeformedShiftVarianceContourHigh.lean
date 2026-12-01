module

public import Gaussian.DeformedShiftVarianceContourNativeCorridor
public import Gaussian.DeformedShiftNativeDerivativeBounds

/-! Large heights in the vertical contour tails only require the ordinary
finite Ward identity and the resolvent height bound. -/

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

namespace LevyProbe

theorem abs_im_le_abs_deformedShiftSubordinatePoint_im
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : z.im ≠ 0) : |z.im| ≤ |(deformedShiftSubordinatePoint u t z).im| := by
  have hUpper (q : ℂ) (hq : 0 < q.im) :
      q.im ≤ (deformedShiftSubordinatePoint u t q).im := by
    have hm := (freeStieltjes_isSubordination hn u (E:=q.re) ht hq).1
    unfold deformedShiftSubordinatePoint
    rw [deformedFreeStieltjesComplex_of_im_nonneg u t hq.le,Complex.add_im,Complex.im_ofReal_mul]
    exact le_add_of_nonneg_right (mul_nonneg ht hm.le)
  rcases lt_or_gt_of_ne hz with h | h
  · have hc : 0 < (conj z).im := by simpa only [Complex.conj_im,neg_pos] using h
    have hA := hUpper (conj z) hc
    rw [deformedShiftSubordinatePoint_conj u t hz,Complex.conj_im,Complex.conj_im] at hA
    have hNeg : (deformedShiftSubordinatePoint u t z).im < 0 := neg_pos.mp
      ((neg_pos.mpr h).trans_le hA)
    simpa only [abs_of_neg h,abs_of_neg hNeg] using hA
  · have hA := hUpper z h
    simpa only [abs_of_pos h,abs_of_pos (h.trans_le hA)] using hA

theorem norm_deformedShiftSubordinatePole_le_inv_abs_height
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : z.im ≠ 0) (j : Fin n) :
    ‖deformedShiftSubordinatePole u t z j‖ ≤ |z.im|⁻¹ := by
  let w := deformedShiftSubordinatePoint u t z
  let v := (eigenvalue u j:ℂ)-w
  have hV : |z.im| ≤ ‖v‖ := (abs_im_le_abs_deformedShiftSubordinatePoint_im hn u ht hz).trans
    (by simpa only [v,Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg] using Complex.abs_im_le_norm v)
  have hZ := abs_pos.mpr hz
  change ‖v⁻¹‖ ≤ _
  rw [norm_inv]
  exact (inv_le_inv₀ (hZ.trans_le hV) hZ).mpr hV

theorem norm_deformedShiftSubordinateProductTrace_le_inv_time
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    ‖deformedShiftSubordinateProductTrace u t z w‖ ≤ t⁻¹ := by
  unfold deformedShiftSubordinateProductTrace
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (by simp only [norm_mul]))
    (by positivity)).trans (deformedShiftSubordinatePole_mixed_abs_average_le hn u ht hz hw)

theorem norm_deformedShiftSubordinateProductTrace_le_inv_height_sqrt_time
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    ‖deformedShiftSubordinateProductTrace u t z w‖ ≤ (|z.im| * Real.sqrt t)⁻¹ := by
  let a (j : Fin n) := ‖deformedShiftSubordinatePole u t w j‖
  let N := (n:ℝ)⁻¹
  have hN : 0 ≤ N := by unfold N; positivity
  have hn' : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have ha : N*(∑ j, a j^2) ≤ t⁻¹ := by
    rw [← one_div t]
    apply (le_div_iff₀ ht).mpr
    have hW := (deformedShiftSubordinatePole_ward_lt_one hn u ht hw).le
    simpa [N,a,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hW
  have hAvg : N*(∑ j, a j) ≤ (Real.sqrt t)⁻¹ := by
    have hL : 0 ≤ N*(∑ j, a j) := by positivity
    apply (sq_le_sq₀ hL (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp
    have hC := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) a (fun _ => (1:ℝ))
    simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hC
    rw [inv_pow,Real.sq_sqrt ht.le,mul_pow]
    refine le_trans ?_ ha
    have hLe := mul_le_mul_of_nonneg_left hC (sq_nonneg N)
    convert hLe using 1
    unfold N
    field_simp [hn']
  let hZ := abs_pos.mpr hz
  unfold deformedShiftSubordinateProductTrace
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ N*(∑ j, ‖deformedShiftSubordinatePole u t z j‖*a j) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (by simp only [a,norm_mul])) hN
    _ ≤ N*(∑ j, |z.im|⁻¹*a j) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (norm_deformedShiftSubordinatePole_le_inv_abs_height hn u ht.le hz j) (norm_nonneg _)) hN
    _ ≤ _ := by
      rw [← Finset.mul_sum,mul_left_comm,mul_inv]
      exact mul_le_mul_of_nonneg_left hAvg (inv_nonneg.mpr hZ.le)

theorem norm_deformedShiftVarianceContourPrimitive_le_of_separation
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t k A : ℝ}
    (ht : 0 < t) (hk : 0 < k) {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0)
    (hPhy : k ≤ ‖z-w‖)
    (hSep : k ≤ ‖deformedShiftSubordinatePoint u t z-deformedShiftSubordinatePoint u t w‖)
    (hDer : ‖1+(t:ℂ)*deriv (deformedFreeStieltjesComplex u t) z‖ ≤ A) :
    ‖deformedShiftVarianceContourPrimitive u t z w‖ ≤ (A+1)/k := by
  let m := deformedFreeStieltjesComplex u t
  let W := deformedShiftSubordinatePoint u t z-deformedShiftSubordinatePoint u t w
  have hA : 0 ≤ A := (norm_nonneg _).trans hDer
  have hzw : z ≠ w := sub_ne_zero.mp (norm_pos_iff.mp (hk.trans_le hPhy))
  have hEq : z-w+(t:ℂ)*(m z-m w) = W := by unfold W deformedShiftSubordinatePoint m; ring
  rw [deformedShiftVarianceContourPrimitive_eq_subordinate_sub_physical_pole hn u ht hz hw hzw,hEq]
  apply (norm_sub_le _ _).trans
  rw [norm_div,norm_inv,add_div,one_div]
  exact add_le_add
    ((div_le_div_of_nonneg_right hDer (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left hA hk hSep))
    ((inv_le_inv₀ (hk.trans_le hPhy) hk).mpr hPhy)

/-- The primitive involving a divided difference has an integrable high
vertical tail once the lower argument has much smaller characteristic height. -/
theorem norm_deformedShiftVarianceContourWeightedPrimitive_high_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0)
    (hPhy : |w.im| ≤ |z.im|/2)
    (hSep : |(deformedShiftSubordinatePoint u t w).im| ≤ |z.im|/2)
    (htHigh : 4*t ≤ |z.im|^2) :
    ‖deformedShiftVarianceContourWeightedPrimitive u t z w‖ ≤ 6*Real.sqrt t/|z.im|^2 := by
  let Y := |z.im|
  let W := deformedShiftSubordinatePoint u t z
  let W' := deformedShiftSubordinatePoint u t w
  have hY : 0 < Y := abs_pos.mpr hz
  have hPhys : Y/2 ≤ ‖z-w‖ := by
    have h := abs_sub_abs_le_abs_sub z.im w.im
    exact (by linarith only [h,hPhy] : Y/2 ≤ |z.im-w.im|).trans (Complex.abs_im_le_norm (z-w))
  have hChar : Y/2 ≤ ‖W-W'‖ := by
    have h := abs_sub_abs_le_abs_sub W.im W'.im
    have hW := abs_im_le_abs_deformedShiftSubordinatePoint_im hn u ht.le hz
    exact (by linarith only [h,hW,hSep] : Y/2 ≤ |W.im-W'.im|).trans (Complex.abs_im_le_norm (W-W'))
  have hResponse : ‖1+(t:ℂ)*deriv (deformedFreeStieltjesComplex u t) z‖ ≤ 2 := by
    have hm := norm_deriv_deformedFreeStieltjesComplex_le hn u ht hz
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
    have hS : t*(4/Y^2) ≤ 1 := by rw [← mul_div_assoc,div_le_one (sq_pos_of_pos hY)]; linarith
    have hh := mul_le_mul_of_nonneg_left hm ht.le
    linarith only [hh,hS]
  have hP : ‖deformedShiftVarianceContourPrimitive u t z w‖ ≤ 3/(Y/2) := by
    simpa only [show (2:ℝ)+1=3 by norm_num] using
      norm_deformedShiftVarianceContourPrimitive_le_of_separation hn u ht (half_pos hY)
        hz hw hPhys hChar hResponse
  have hB := norm_deformedShiftSubordinateProductTrace_le_inv_height_sqrt_time hn u ht hz hw
  rw [deformedShiftVarianceContourWeightedPrimitive_eq_mul hn u ht hz hw,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg ht.le]
  calc
    _ ≤ t*(Y*Real.sqrt t)⁻¹*(3/(Y/2)) := by
      gcongr
    _ = _ := by
      have hR := Real.sqrt_pos.mpr ht
      field_simp [hY.ne',hR.ne']
      rw [Real.sq_sqrt ht.le]
      ring

end LevyProbe
