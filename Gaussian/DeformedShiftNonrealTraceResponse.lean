module

public import Gaussian.DeformedShiftDenominatorStability
public import Gaussian.DeformedShiftSchurTrace
public import Gaussian.DeformedShiftTraceReflection

/-! The actual Schur deletion response and its global rank cap on both half-planes. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace LevyProbe

private theorem minorResolvent_apply_eq_sub_nonreal
    {n : ℕ} (w : UpperEntries n) (i : Fin n)
    (j k : {a : Fin n // a ≠ i}) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    minorResolvent w i E η j k =
      resolventEntry w j k E η-
        resolventEntry w j i E η*(diagonalResolvent w i E η)⁻¹*resolventEntry w i k E η := by
  have hR : diagonalResolvent w i E η ≠ 0 := by
    intro h
    have hA := abs_height_le_norm_deformedShiftSchurDenominator w i E hη
    rw [deformedShiftSchurDenominator,h,inv_zero,neg_zero,norm_zero] at hA
    exact (abs_pos.mpr hη).not_ge hA
  let R := Matrix.of (fun j k => resolventEntry w j k E η)
  have hA : shiftedMatrix w E η * R = 1 := shiftedMatrix_mul_resolvent w E η hη
  have h := inverse_principalComplement_apply (shiftedMatrix w E η) R hA i hR j k
  let e : {a : Fin n // a ≠ i} → Fin n := Subtype.val
  have hShift : shiftedMatrix w E η = complexifiedMatrix w-((E : ℂ)+(η : ℂ)*Complex.I) • 1 := by
    rw [Matrix.smul_one_eq_diagonal]
    rfl
  have hSub : (shiftedMatrix w E η).submatrix e e =
      (complexifiedMatrix w).submatrix e e-((E : ℂ)+(η : ℂ)*Complex.I) • 1 := by
    rw [hShift]
    ext a b
    simp [e,Matrix.one_apply,Subtype.ext_iff]
  change ((shiftedMatrix w E η).submatrix e e)⁻¹ j k = _ at h
  rw [hSub] at h
  exact h

/-- The difference of the full trace and the genuine minor trace is the
Schur response at every nonreal height, with exact normalization. -/
theorem traceResolvent_sub_normalizedMinor_eq_schurTraceResponse_of_ne
    {n : ℕ} (w : UpperEntries n) (i : Fin n) (E : ℝ)
    {η : ℝ} (hη : η ≠ 0) :
    (n : ℂ)*(traceResolvent w E η-normalizedMinorResolventTrace w i E η) =
      diagonalResolvent w i E η*(1+deformedShiftSchurTraceResponse w i E η) := by
  let r := diagonalResolvent w i E η
  let Q (j : {a : Fin n // a ≠ i}) :=
    (minorResolvent w i E η *ᵥ fun k => complexifiedMatrix w k i) j
  have hN : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt i.isLt).ne'
  have hr : r ≠ 0 := by
    intro h
    have hA := abs_height_le_norm_deformedShiftSchurDenominator w i E hη
    change |η| ≤ ‖-r⁻¹‖ at hA
    rw [h,inv_zero,neg_zero,norm_zero] at hA
    exact (abs_pos.mpr hη).not_ge hA
  have hSub (j : {a : Fin n // a ≠ i}) :
      diagonalResolvent w j E η-minorResolvent w i E η j j = r*(Q j)^2 := by
    rw [minorResolvent_apply_eq_sub_nonreal w i j j E hη]
    change resolventEntry w j j E η-
      (resolventEntry w j j E η-resolventEntry w j i E η*r⁻¹*resolventEntry w i j E η) = _
    rw [sub_sub_cancel,resolventEntry_symmetric w i j E η,
      resolventEntry_column_eq_minor_mulVec w i j E η hη]
    change (-r*Q j)*r⁻¹*(-r*Q j) = _
    field_simp [hr]
  change (n : ℂ)*(((∑ j, diagonalResolvent w j E η)/(n : ℂ))-
    ((∑ j, minorResolvent w i E η j j)/(n : ℂ))) = r*(1+∑ j, (Q j)^2)
  rw [← sub_div,mul_div_cancel₀ _ hN,Fintype.sum_eq_add_sum_subtype_ne _ i,
    add_sub_assoc,← Finset.sum_sub_distrib]
  simp_rw [hSub]
  rw [← Finset.mul_sum,mul_add,mul_one]

/-- The Schur deletion expression has the global reciprocal-height cap
from rank one even on the exceptional event. -/
theorem norm_deformedShiftSchurTraceRatio_le
    {n : ℕ} (w : UpperEntries n) (i : Fin n) (E : ℝ)
    {η : ℝ} (hη : η ≠ 0) :
    ‖(1+deformedShiftSchurTraceResponse w i E η)/deformedShiftSchurDenominator w i E η‖ ≤ 2/|η| := by
  have h := traceResolvent_sub_normalizedMinor_eq_schurTraceResponse_of_ne w i E hη
  have hG : diagonalResolvent w i E η = -(deformedShiftSchurDenominator w i E η)⁻¹ := by
    rw [inv_deformedShiftSchurDenominator_eq_neg_diagonalResolvent,neg_neg]
  rw [hG] at h
  have hMul : (-(n : ℂ))*(traceResolvent w E η-normalizedMinorResolventTrace w i E η) =
      (1+deformedShiftSchurTraceResponse w i E η)/deformedShiftSchurDenominator w i E η := by
    rw [neg_mul,h,div_eq_mul_inv]
    ring
  rw [← hMul,norm_mul,norm_neg,Complex.norm_natCast]
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  refine (mul_le_mul_of_nonneg_left (norm_traceResolvent_sub_normalizedMinor_le_inv_abs_height
    w i E hη) hN.le).trans_eq ?_
  field_simp [hN.ne',(abs_pos.mpr hη).ne']

end LevyProbe
