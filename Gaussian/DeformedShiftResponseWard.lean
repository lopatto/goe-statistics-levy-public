module

public import Gaussian.DeformedShiftSchurNonrealMoments
public import Gaussian.DeformedShiftSchurQuadratic
public import Gaussian.DeformedShiftNativeDerivativeBounds

/-! The LSY deletion response has the Ward variance scale in both half-planes. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace LevyProbe

/-- The exact normalized Ward identity can be expressed without a sign
choice for the imaginary part of the spectral variable. -/
theorem squaredFrobenius_minorResolvent_eq_abs_im_normalizedTrace
    {n : ℕ} (w : UpperEntries n) (i : Fin n) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    squaredFrobenius (minorResolvent w i E η) =
      (n : ℝ)*|(normalizedMinorResolventTrace w i E η).im|/|η| := by
  let R := minorResolvent w i E η
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have ht : R.trace.im = (n : ℝ)*(normalizedMinorResolventTrace w i E η).im := by
    rw [normalizedMinorResolventTrace,← Complex.ofReal_natCast,Complex.div_ofReal_im]
    change _ = (n : ℝ)*(R.trace.im/(n : ℝ))
    field_simp [hN.ne']
  have hWard : squaredFrobenius R = R.trace.im/η :=
    minorResolvent_sum_norm_sq_eq_trace_im_div_height w i E η hη
  have h := congrArg abs hWard
  simpa only [abs_of_nonneg (squaredFrobenius_nonneg R),abs_div,ht,abs_mul,abs_of_pos hN] using h

/-- The two additional inverse height factors come from the square of the
minor resolvent. Its remaining Frobenius factor is exactly the Ward trace. -/
theorem squaredFrobenius_minorResolvent_square_le_abs_im_normalizedTrace
    {n : ℕ} (w : UpperEntries n) (i : Fin n) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    squaredFrobenius (minorResolvent w i E η*minorResolvent w i E η) ≤
      (n : ℝ)*|(normalizedMinorResolventTrace w i E η).im|/|η|^3 := by
  let R := minorResolvent w i E η
  have hWardAbs : squaredFrobenius R = (n : ℝ)*|(normalizedMinorResolventTrace w i E η).im|/|η| :=
    squaredFrobenius_minorResolvent_eq_abs_im_normalizedTrace w i E hη
  have hR : ‖R‖^2 ≤ |η|⁻¹^2 := pow_le_pow_left₀ (norm_nonneg _)
    (opNorm_minorResolvent_le_inv_abs_height w i E hη) 2
  calc
    _ ≤ ‖R‖^2*squaredFrobenius R := squaredFrobenius_mul_left R R
    _ ≤ |η|⁻¹^2*squaredFrobenius R :=
      mul_le_mul_of_nonneg_right hR (squaredFrobenius_nonneg R)
    _ = _ := by rw [hWardAbs]; field_simp [(abs_pos.mpr hη).ne']

/-- The conditional response Wick moment uses the Ward bound at an
arbitrary nonreal height, with no use of the random matrix local law. -/
theorem integral_norm_sq_deformedShiftSchurTraceResponseCentered_le_of_ne
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0)
    (hTrace : Integrable (fun w => |(normalizedMinorResolventTrace w i z.re z.im).im|) (gaussianFrom u t)) :
    (∫ w, ‖deformedShiftSchurTraceResponseCentered w i t z.re z.im‖^2 ∂gaussianFrom u t) ≤
      (2*t^2/((n : ℝ)*|z.im|^3)) *
        ∫ w, |(normalizedMinorResolventTrace w i z.re z.im).im| ∂gaussianFrom u t := by
  let μ := gaussianFrom u t
  let J := {j : Fin n // j ≠ i}
  let R (w : UpperEntries n) := minorResolvent w i z.re z.im
  let A (w : UpperEntries n) := R w*R w
  let Q (w : UpperEntries n) := deformedShiftSchurTraceResponseCentered w i t z.re z.im
  let X (w : UpperEntries n) := |(normalizedMinorResolventTrace w i z.re z.im).im|
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hA (j k : J) : Measurable (fun w => A w j k) := by
    simp only [A,Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun l _ =>
      (measurable_minorResolvent_apply i j l z.re hz).mul (measurable_minorResolvent_apply i l k z.re hz)
  have hSym (w : UpperEntries n) (j k : J) : A w j k = A w k j := by
    have hT : (A w)ᵀ = A w := by
      simp only [A,R,Matrix.transpose_mul,transpose_minorResolvent_eq_self_of_ne w i z.re hz]
    exact congrArg (fun A : Matrix J J ℂ => A k j) hT
  have hMask (w : UpperEntries n) : A (zeroSites w {i}) = A w := by
    simp only [A,R,minorResolvent_zeroSites_singleton]
  have hEq (w : UpperEntries n) :
      realRowQuadraticForm (A (zeroSites w {i})) (fun j => symmetricFill w i j) -
        ((t/(n : ℝ) : ℝ) : ℂ)*(A (zeroSites w {i})).trace = Q w := by
    have hRow : (fun j : J => symmetricFill w i j) = fun j : J => symmetricFill w j i := by
      funext j
      simp only [symmetricFill,min_comm,max_comm]
    rw [hRow,hMask]
    simp only [A,R,Q,deformedShiftSchurTraceResponseCentered,
      deformedShiftSchurTraceResponse_eq_realRowQuadraticForm_of_ne _ i z.re hz]
    rfl
  have hQ₂ : MemLp Q 2 μ := memLp_deformedShiftSchurTraceResponseCentered_of_ne u hu i ht z.re hz
  have hInt : Integrable (fun w => ‖realRowQuadraticForm (A (zeroSites w {i})) (fun j => symmetricFill w i j) -
      ((t/(n : ℝ) : ℝ) : ℂ)*(A (zeroSites w {i})).trace‖^2) μ := by
    simp_rw [hEq]
    exact hQ₂.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hWick := integral_norm_sq_gaussianMinorRowCentered_eq_frobenius u hu i ht A hA hSym hInt
  dsimp only at hWick
  simp only [hEq] at hWick
  simp only [hMask] at hWick
  have hM : Measurable (fun w => squaredFrobenius (A w)) := by
    unfold squaredFrobenius
    exact Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun k _ => (hA j k).norm.pow_const 2
  have hPt (w : UpperEntries n) : squaredFrobenius (A w) ≤ ((n : ℝ)/|z.im|^3)*X w := by
    refine (squaredFrobenius_minorResolvent_square_le_abs_im_normalizedTrace w i z.re hz).trans_eq ?_
    simp only [X]
    ring
  have hCap : Integrable (fun w => ((n : ℝ)/|z.im|^3)*X w) μ := hTrace.const_mul _
  have hK : Integrable (fun w => squaredFrobenius (A w)) μ :=
    hCap.mono' hM.aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (squaredFrobenius_nonneg _)]
      exact hPt w)
  rw [hWick]
  calc
    _ ≤ 2*(t/(n : ℝ))^2 * (∫ w, ((n : ℝ)/|z.im|^3)*X w ∂μ) :=
      mul_le_mul_of_nonneg_left (integral_mono hK hCap hPt) (by positivity)
    _ = _ := by
      rw [integral_const_mul]
      change _ = (2*t^2/((n : ℝ)*|z.im|^3)) * ∫ w, X w ∂μ
      field_simp [hN.ne']

end LevyProbe
