module

public import Gaussian.DeformedShiftVarianceContourLog

/-! The logarithmic primitive has uniformly small tails at separated
horizontal coordinates and at the remote spectral cutoff. -/

@[expose] public section
noncomputable section

open scoped BigOperators

namespace LevyProbe

theorem norm_deformedShiftVarianceContourLog_far_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0)
    (hGap : 8*Real.sqrt t ≤ |z.re-w.re|) :
    ‖deformedShiftVarianceContourLog u t z w‖ ≤ 6*Real.sqrt t/|z.re-w.re| := by
  let d := |z.re-w.re|
  let D := deformedShiftFreeDividedDifference u t z w
  let B := deformedShiftSubordinateProductTrace u t z w
  let M := deformedFreeStieltjesComplex u t
  have hRt := Real.sqrt_pos.mpr ht
  have hd : 0 < d := (by positivity : 0 < 8*Real.sqrt t).trans_le hGap
  have hE : d ≤ ‖z-w‖ := by simpa only [d,Complex.sub_re] using Complex.abs_re_le_norm (z-w)
  have hzw : z ≠ w := sub_ne_zero.mp (norm_pos_iff.mp (hd.trans_le hE))
  have hDM : ‖M z-M w‖ ≤ 2*(Real.sqrt t)⁻¹ :=
    (norm_sub_le _ _).trans (by linarith only [
      norm_deformedFreeStieltjesComplex_le_inv_sqrt_time hn u ht hz,
      norm_deformedFreeStieltjesComplex_le_inv_sqrt_time hn u ht hw])
  have hD : ‖(t:ℂ)*D‖ ≤ 2*Real.sqrt t/d := by
    rw [show D=(M z-M w)/(z-w) from deformedShiftFreeDividedDifference_of_ne u t hzw,
      norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg ht.le]
    calc
      _ ≤ t*(2*(Real.sqrt t)⁻¹/d) := mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right hDM (norm_nonneg _)).trans
          (div_le_div_of_nonneg_left (by positivity) hd hE)) ht.le
      _ = _ := by
        field_simp [hRt.ne',hd.ne']
        rw [Real.sq_sqrt ht.le]
  have hDsmall : ‖(t:ℂ)*D‖ ≤ 1/4 := hD.trans ((div_le_iff₀ hd).mpr (by linarith only [hGap]))
  have hD₀ : 1/2 ≤ ‖1+(t:ℂ)*D‖ := by
    have h := norm_sub_le (1+(t:ℂ)*D) ((t:ℂ)*D)
    rw [show 1+(t:ℂ)*D-(t:ℂ)*D=1 by ring,norm_one] at h
    linarith only [h,hDsmall]
  have hStable : 1+(t:ℂ)*D ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le hD₀)
  have hEq : B = D/(1+(t:ℂ)*D) := by
    apply (eq_div_iff hStable).mpr
    rw [show D=(M z-M w)/(z-w) from deformedShiftFreeDividedDifference_of_ne u t hzw]
    exact deformedShiftSubordinateProductTrace_mul_one_add_dividedDifference hn u ht.le hz hw hzw
  have hB : ‖(t:ℂ)*B‖ ≤ 4*Real.sqrt t/d := by
    rw [hEq,← mul_div_assoc,norm_div]
    calc
      _ ≤ (2*Real.sqrt t/d)/(1/2) :=
        (div_le_div_of_nonneg_right hD (norm_nonneg _)).trans
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) hD₀)
      _ = _ := by ring
  have hBsmall : ‖(t:ℂ)*B‖ ≤ 1/2 := hB.trans ((div_le_iff₀ hd).mpr (by linarith only [hGap]))
  exact (norm_deformedShiftVarianceContourLog_le_of_scaled_trace_le_half u t z w hBsmall).trans
    ((mul_le_mul_of_nonneg_left hB (by norm_num)).trans_eq (by ring))

theorem norm_scaled_deformedShiftSubordinateProductTrace_le_of_right_pole
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    {z w : ℂ} (hz : z.im ≠ 0) (hPole : ∀ j, ‖deformedShiftSubordinatePole u t w j‖ ≤ M) :
    ‖(t:ℂ)*deformedShiftSubordinateProductTrace u t z w‖ ≤ Real.sqrt t*M := by
  let a (j : Fin n) := ‖deformedShiftSubordinatePole u t z j‖
  let b (j : Fin n) := ‖deformedShiftSubordinatePole u t w j‖
  let N := (n:ℝ)⁻¹
  have hN : 0 ≤ N := by unfold N; positivity
  have hA := normalized_sum_deformedShiftSubordinatePole_norm_le_inv_sqrt hn u ht hz
  rw [deformedShiftSubordinateProductTrace,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,
    Complex.norm_real,Real.norm_of_nonneg ht.le]
  calc
    _ ≤ t*(N*(∑ j, a j*b j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans_eq (by simp only [a,b,norm_mul])) hN) ht.le
    _ ≤ t*(N*(∑ j, a j*M)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hPole j) (norm_nonneg _)) hN) ht.le
    _ = (t*M)*(N*(∑ j, a j)) := by rw [← Finset.sum_mul]; ring
    _ ≤ (t*M)*(Real.sqrt t)⁻¹ := mul_le_mul_of_nonneg_left hA (mul_nonneg ht.le hM)
    _ = _ := by
      field_simp [(Real.sqrt_pos.mpr ht).ne']
      rw [Real.sq_sqrt ht.le]
      ring

theorem norm_deformedShiftSubordinatePole_remote_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    {w : ℂ} (hw : w.im ≠ 0) (hW : R ≤ |w.re|) (hT : Real.sqrt t ≤ R/4)
    (hSpectrum : ∀ j, |eigenvalue u j| ≤ R/4) (j : Fin n) :
    ‖deformedShiftSubordinatePole u t w j‖ ≤ 2/R := by
  let m := deformedFreeStieltjesComplex u t w
  let V := (eigenvalue u j:ℂ)-deformedShiftSubordinatePoint u t w
  have hM : t*|m.re| ≤ Real.sqrt t := by
    calc
      _ ≤ t*‖m‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm m) ht.le
      _ ≤ t*(Real.sqrt t)⁻¹ := mul_le_mul_of_nonneg_left
        (norm_deformedFreeStieltjesComplex_le_inv_sqrt_time hn u ht hw) ht.le
      _ = _ := by
        field_simp [(Real.sqrt_pos.mpr ht).ne']
        exact (Real.sq_sqrt ht.le).symm
  have hRe : V.re = eigenvalue u j-w.re-t*m.re := by
    simp only [V,deformedShiftSubordinatePoint,Complex.sub_re,Complex.ofReal_re,
      Complex.add_re,Complex.re_ofReal_mul,m]
    ring
  have hAbs : |w.re| ≤ |V.re|+|eigenvalue u j|+t*|m.re| := by
    have hId : w.re = -V.re+eigenvalue u j-t*m.re := by rw [hRe]; ring
    calc
      _ = |(-V.re+eigenvalue u j)-(t*m.re)| := congrArg abs hId
      _ ≤ |(-V.re+eigenvalue u j)|+|t*m.re| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul,abs_of_pos ht]
        exact add_le_add ((abs_add_le _ _).trans_eq (by rw [abs_neg])) le_rfl
  have hGap : R/2 ≤ ‖V‖ := ((by linarith only [hAbs,hW,hSpectrum j,hM,hT] : R/2 ≤ |V.re|)).trans
    (Complex.abs_re_le_norm _)
  change ‖V⁻¹‖ ≤ _
  rw [norm_inv,show 2/R=(R/2)⁻¹ by ring]
  exact (inv_le_inv₀ ((half_pos hR).trans_le hGap) (half_pos hR)).mpr hGap

end LevyProbe
