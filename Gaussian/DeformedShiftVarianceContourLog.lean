module

public import Gaussian.DeformedShiftVarianceContourHigh
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The variance primitive is the logarithmic derivative of the finite
product trace on its natural positive-real-part domain. -/

@[expose] public section
noncomputable section

open scoped BigOperators

namespace LevyProbe

theorem norm_scaled_deformedShiftSubordinateProductTrace_lt_one
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    ‖(t:ℂ)*deformedShiftSubordinateProductTrace u t z w‖ < 1 := by
  let A (j : Fin n) := ‖deformedShiftSubordinatePole u t z j‖
  let B (j : Fin n) := ‖deformedShiftSubordinatePole u t w j‖
  let N := t/(n:ℝ)
  have hN : 0 ≤ N := by unfold N; positivity
  have hPair (j : Fin n) : A j*B j ≤ (A j^2+B j^2)/2 := by
    nlinarith only [sq_nonneg (A j-B j)]
  have hAz : N*(∑ j, A j^2)<1 := deformedShiftSubordinatePole_ward_lt_one hn u ht hz
  have hBz : N*(∑ j, B j^2)<1 := deformedShiftSubordinatePole_ward_lt_one hn u ht hw
  have hM : ‖(t:ℂ)*deformedShiftSubordinateProductTrace u t z w‖ ≤ N*(∑ j, A j*B j) := by
    rw [deformedShiftSubordinateProductTrace,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,
      Complex.norm_real,Real.norm_of_nonneg ht.le,← mul_assoc,← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (by simp [A,B])) hN
  refine hM.trans_lt ?_
  calc
    _ ≤ N*(∑ j, (A j^2+B j^2)/2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hPair j) hN
    _ = (N*(∑ j, A j^2)+N*(∑ j, B j^2))/2 := by
      rw [← Finset.sum_div,Finset.sum_add_distrib]
      ring
    _ < _ := by linarith only [hAz,hBz]

theorem normalized_sum_deformedShiftSubordinatePole_norm_le_inv_sqrt
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : z.im ≠ 0) :
    (n:ℝ)⁻¹*(∑ j, ‖deformedShiftSubordinatePole u t z j‖) ≤ (Real.sqrt t)⁻¹ := by
  let a (j : Fin n) := ‖deformedShiftSubordinatePole u t z j‖
  let N := (n:ℝ)⁻¹
  have hN : 0 ≤ N := by unfold N; positivity
  have hn' : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hW : N*(∑ j, a j^2) ≤ t⁻¹ := by
    rw [← one_div t]
    apply (le_div_iff₀ ht).mpr
    simpa [N,a,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using
      (deformedShiftSubordinatePole_ward_lt_one hn u ht hz).le
  change N*(∑ j, a j) ≤ _
  have hL : 0 ≤ N*(∑ j, a j) := by positivity
  apply (sq_le_sq₀ hL (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) a (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hC
  rw [inv_pow,Real.sq_sqrt ht.le,mul_pow]
  refine le_trans ?_ hW
  have hLe := mul_le_mul_of_nonneg_left hC (sq_nonneg N)
  convert hLe using 1
  unfold N
  field_simp [hn']

theorem norm_deformedFreeStieltjesComplex_le_inv_sqrt_time
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : z.im ≠ 0) :
    ‖deformedFreeStieltjesComplex u t z‖ ≤ (Real.sqrt t)⁻¹ := by
  rw [deformedFreeStieltjesComplex_eq_stieltjesVector hn u ht.le hz,stieltjesVector,Fintype.card_fin,
    norm_mul,norm_inv,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
    (normalized_sum_deformedShiftSubordinatePole_norm_le_inv_sqrt hn u ht hz)

def deformedShiftVarianceContourLog {n : ℕ} (u : UpperEntries n) (t : ℝ) (z w : ℂ) : ℂ :=
  Complex.log (1-(t:ℂ)*deformedShiftSubordinateProductTrace u t z w)

theorem hasDerivAt_deformedShiftVarianceContourLog_first
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    HasDerivAt (fun v => deformedShiftVarianceContourLog u t v w)
      (-deformedShiftVarianceContourPrimitive u t z w) z := by
  let B (q : ℂ) := deformedShiftSubordinateProductTrace u t q w
  let A (q : ℂ) := 1-(t:ℂ)*B q
  have hB := (hasDerivAt_deformedShiftSubordinateProductTrace_first hn u (z':=w) ht hz).differentiableAt.hasDerivAt
  have hA : HasDerivAt A (-(t:ℂ)*deriv B z) z := by
    simpa only [A,B,neg_mul,zero_sub] using
      (hasDerivAt_const z (1:ℂ)).fun_sub (hB.const_mul (t:ℂ))
  have hW := norm_scaled_deformedShiftSubordinateProductTrace_lt_one hn u ht hz hw
  have hR : 0 < (A z).re := by
    have hRe := Complex.re_le_norm ((t:ℂ)*B z)
    change 0 < (1-(t:ℂ)*B z).re
    rw [Complex.sub_re,Complex.one_re]
    exact sub_pos.mpr (hRe.trans_lt hW)
  have hD := (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hR))).comp z hA
  change HasDerivAt (Complex.log ∘ A) (-deformedShiftVarianceContourPrimitive u t z w) z
  rw [deformedShiftVarianceContourPrimitive_eq hn u ht hz hw]
  convert hD using 1
  unfold A B
  rw [div_eq_mul_inv]
  ring

theorem norm_deformedShiftVarianceContourLog_le_of_scaled_trace_le_half
    {n : ℕ} (u : UpperEntries n) (t : ℝ) (z w : ℂ)
    (hB : ‖(t:ℂ)*deformedShiftSubordinateProductTrace u t z w‖ ≤ 1/2) :
    ‖deformedShiftVarianceContourLog u t z w‖ ≤
      (3/2:ℝ)*‖(t:ℂ)*deformedShiftSubordinateProductTrace u t z w‖ := by
  unfold deformedShiftVarianceContourLog
  rw [sub_eq_add_neg]
  simpa only [norm_neg] using Complex.norm_log_one_add_half_le_self
    (z:= -((t:ℂ)*deformedShiftSubordinateProductTrace u t z w)) (by simpa only [norm_neg] using hB)

end LevyProbe
