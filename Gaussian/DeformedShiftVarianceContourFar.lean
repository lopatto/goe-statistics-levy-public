module

public import Gaussian.DeformedShiftVarianceContourSeparatedWard

/-! A bound with integrable separation decay that only uses the imaginary
part of the initial Stieltjes transform. -/

@[expose] public section
noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

theorem normalized_sum_sq_deformedShiftVarianceContourRaisedPole
    {n : ℕ} (u : UpperEntries n) (t : ℝ) (z : ℂ) {k : ℝ} (hk : 0 < k) :
    let w := ((deformedShiftSubordinatePoint u t z).re:ℂ)+(k:ℂ)*Complex.I
    (n:ℝ)⁻¹*(∑ j, ‖deformedShiftVarianceContourRaisedPole u t z k j‖^2) =
      (stieltjesVector (eigenvalue u) w).im/k := by
  intro w
  have hw : w.im = k := by simp [w,Complex.mul_im]
  have hTerm (j : Fin n) : w.im/Complex.normSq ((eigenvalue u j:ℂ)-w) =
      k*‖inversePole (eigenvalue u) w j‖^2 := by
    rw [hw,Complex.sq_norm,inversePole,map_inv₀,div_eq_mul_inv]
  rw [stieltjesVector_im]
  simp_rw [hTerm,← Finset.mul_sum,Fintype.card_fin]
  change (n:ℝ)⁻¹*(∑ j, ‖inversePole (eigenvalue u) w j‖^2) =
    (n:ℝ)⁻¹*(k*∑ j, ‖inversePole (eigenvalue u) w j‖^2)/k
  field_simp [hk.ne']

/-- The characteristic and physical arguments both separated by scale
`k` give a `k^{-3/2}` bound for the weighted variance primitive. -/
theorem norm_deformedShiftVarianceContourWeightedPrimitive_separated_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t k M A : ℝ}
    (ht : 0 < t) (hk : 0 < k) {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0)
    (hPhy : k ≤ ‖z-w‖)
    (hSep : k ≤ ‖deformedShiftSubordinatePoint u t z-deformedShiftSubordinatePoint u t w‖)
    (hRawZ : (stieltjesVector (eigenvalue u)
      (((deformedShiftSubordinatePoint u t z).re:ℂ)+(k:ℂ)*Complex.I)).im ≤ M)
    (hRawW : (stieltjesVector (eigenvalue u)
      (((deformedShiftSubordinatePoint u t w).re:ℂ)+(k:ℂ)*Complex.I)).im ≤ M)
    (hDer : ‖1+(t:ℂ)*deriv (deformedFreeStieltjesComplex u t) z‖ ≤ A) :
    ‖deformedShiftVarianceContourWeightedPrimitive u t z w‖ ≤
      6*(A+1)*Real.sqrt (M*t)/(k*Real.sqrt k) := by
  let m := deformedFreeStieltjesComplex u t
  let P := deformedShiftVarianceContourPrimitive u t z w
  let B := deformedShiftSubordinateProductTrace u t z w
  let W := deformedShiftSubordinatePoint u t z-deformedShiftSubordinatePoint u t w
  have hA : 0 ≤ A := (norm_nonneg _).trans hDer
  have hzw : z ≠ w := sub_ne_zero.mp (norm_pos_iff.mp (hk.trans_le hPhy))
  have hEq : z-w+(t:ℂ)*(m z-m w) = W := by unfold W deformedShiftSubordinatePoint m; ring
  have hzRaw := normalized_sum_sq_deformedShiftVarianceContourRaisedPole u t z hk
  have hwRaw := normalized_sum_sq_deformedShiftVarianceContourRaisedPole u t w hk
  dsimp only at hzRaw hwRaw
  have hM : 0 ≤ M := by
    have h : 0 ≤ M/k := by
      refine le_trans ?_ (div_le_div_of_nonneg_right hRawZ hk.le)
      rw [← hzRaw]
      positivity
    simpa only [zero_mul] using (le_div_iff₀ hk).mp h
  have hB : ‖B‖ ≤ 6*Real.sqrt (M/(k*t)) :=
    norm_deformedShiftSubordinateProductTrace_separatedWard_le hn u ht hk hz hw hSep
      (hzRaw.trans_le (div_le_div_of_nonneg_right hRawZ hk.le))
      (hwRaw.trans_le (div_le_div_of_nonneg_right hRawW hk.le))
  have hP : ‖P‖ ≤ (A+1)/k := by
    rw [show P = (1+(t:ℂ)*deriv m z)/W-(z-w)⁻¹ from
      (deformedShiftVarianceContourPrimitive_eq_subordinate_sub_physical_pole hn u ht hz hw hzw).trans
        (by rw [hEq])]
    apply (norm_sub_le _ _).trans
    rw [norm_div,norm_inv,add_div,one_div]
    exact add_le_add
      ((div_le_div_of_nonneg_right hDer (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left hA hk hSep))
      ((inv_le_inv₀ (hk.trans_le hPhy) hk).mpr hPhy)
  have hRoot : t*Real.sqrt (M/(k*t)) = Real.sqrt (M*t)/Real.sqrt k := by
    rw [Real.sqrt_div hM,Real.sqrt_mul hk.le,Real.sqrt_mul hM]
    have hK := Real.sqrt_pos.mpr hk
    have hT := Real.sqrt_pos.mpr ht
    field_simp [hK.ne',hT.ne']
    rw [Real.sq_sqrt ht.le]
    ring
  rw [deformedShiftVarianceContourWeightedPrimitive_eq_mul hn u ht hz hw,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg ht.le]
  change t*‖B‖*‖P‖ ≤ _
  calc
    _ ≤ t*(6*Real.sqrt (M/(k*t)))*((A+1)/k) := by
      gcongr
    _ = _ := by
      rw [show t*(6*Real.sqrt (M/(k*t))) = 6*(t*Real.sqrt (M/(k*t))) by ring,hRoot]
      ring

end LevyProbe
