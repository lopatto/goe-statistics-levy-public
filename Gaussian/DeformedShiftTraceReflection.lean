module

public import Gaussian.DeformedShiftPaddedResolvent
public import Gaussian.GOECharacteristicCovarianceReflect
public import Gaussian.DeformedSchurError

/-! Exact two-half-plane reflection for full and cavity normalized traces. -/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Matrix

namespace LevyProbe

private theorem trace_resolventMatrix_reflect_height {n : ℕ} (w : UpperEntries n) (E η : ℝ) :
    (resolventMatrix w E (-η)).trace = conj (resolventMatrix w E η).trace := by
  simp only [trace_resolventMatrix_eq_sum_helfferScalarResolvent,helfferScalarResolvent_neg_height,map_sum]

theorem traceResolvent_reflect_height {n : ℕ} (w : UpperEntries n) (E η : ℝ) :
    traceResolvent w E (-η) = conj (traceResolvent w E η) := by
  change (resolventMatrix w E (-η)).trace/(n : ℂ) = conj ((resolventMatrix w E η).trace/(n : ℂ))
  rw [trace_resolventMatrix_reflect_height,map_div₀,map_natCast]

theorem normalizedMinorResolventTrace_reflect_height {n : ℕ} (w : UpperEntries n)
    (i : Fin n) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    normalizedMinorResolventTrace w i E (-η) = conj (normalizedMinorResolventTrace w i E η) := by
  have h := trace_resolventMatrix_reflect_height (zeroSites w {i}) E η
  rw [trace_resolventMatrix_zeroSites_singleton_eq_minor_add_zeroPole w i E (neg_ne_zero.mpr hη),
    trace_resolventMatrix_zeroSites_singleton_eq_minor_add_zeroPole w i E hη,
    helfferScalarResolvent_neg_height,map_add] at h
  have hEq := add_right_cancel h
  rw [normalizedMinorResolventTrace,normalizedMinorResolventTrace,hEq,map_div₀,map_natCast]

/-- Removing one site costs at most a single inverse-size reciprocal-height
error, on either half-plane. -/
theorem norm_traceResolvent_sub_normalizedMinor_le_inv_abs_height
    {n : ℕ} (w : UpperEntries n) (i : Fin n) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    ‖traceResolvent w E η-normalizedMinorResolventTrace w i E η‖ ≤
      2/((n : ℝ)*|η|) := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have hUp (y : ℝ) (hy : 0 < y) :
      ‖traceResolvent w E y-normalizedMinorResolventTrace w i E y‖ ≤ 2/((n : ℝ)*y) := by
    rw [normalizedMinorResolventTrace_eq_activeTrace w i E y hy.ne']
    simpa only [Finset.card_singleton,Nat.cast_one,mul_one] using
      norm_traceResolvent_sub_active_le hn w {i} E y hy
  rcases lt_or_gt_of_ne hη with h | h
  · have hpos : 0 < -η := neg_pos.mpr h
    have hM := hUp (-η) hpos
    have hF : traceResolvent w E η = conj (traceResolvent w E (-η)) := by
      simpa only [neg_neg] using traceResolvent_reflect_height w E (-η)
    have hMinor : normalizedMinorResolventTrace w i E η = conj (normalizedMinorResolventTrace w i E (-η)) := by
      simpa only [neg_neg] using normalizedMinorResolventTrace_reflect_height w i E hpos.ne'
    rw [abs_of_neg h,hF,hMinor,← map_sub,Complex.norm_conj]
    exact hM
  · rw [abs_of_pos h]
    exact hUp η h

end LevyProbe
