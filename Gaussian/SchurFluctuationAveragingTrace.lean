module

public import Gaussian.DeformedSchurError
import Comparison.ExpectationBounds

/-! Expected imaginary minor trace from a full-trace good event. -/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped BigOperators

namespace LevyProbe

/-- The normalized trace of the true one-deletion resolvent has the global
inverse-height bound. -/
theorem norm_normalizedMinorResolventTrace_le_inv_height {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    ‖normalizedMinorResolventTrace y i E η‖ ≤ η⁻¹ := by
  let J := {j : Fin n // j ≠ i}
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hJ : Fintype.card J ≤ n := by
    simpa only [J, Fintype.card_fin] using Fintype.card_subtype_le (fun j : Fin n => j ≠ i)
  rw [normalizedMinorResolventTrace, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hn).2
  unfold Matrix.trace
  calc
    _ ≤ ∑ j : J, ‖minorResolvent y i E η j j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : J, η⁻¹ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [minorResolvent_apply_eq_padded y i j j E η hη.ne']
      simpa only [diagonalResolvent, one_div] using
        norm_diagonalResolvent_le_inv (zeroSites y {i}) j E η hη
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm η⁻¹]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJ) (inv_nonneg.mpr hη.le)

/-- The imaginary part of the true one-deletion trace is nonnegative,
including when the minor has dimension zero. -/
theorem im_normalizedMinorResolventTrace_nonneg {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    0 ≤ (normalizedMinorResolventTrace y i E η).im := by
  rw [normalizedMinorResolventTrace,
    show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
    Complex.div_ofReal_im, Matrix.trace, Complex.im_sum]
  apply div_nonneg _ (Nat.cast_nonneg n)
  refine Finset.sum_nonneg fun j _ => ?_
  change 0 ≤ (minorResolvent y i E η j j).im
  rw [minorResolvent_apply_eq_padded y i j j E η hη.ne']
  exact (diagonalResolvent_im_pos (zeroSites y {i}) j E η hη).le

/-- For `universalityperturbation2`, control the expected imaginary trace of
the true minor by a full-trace cap on a good event and the bad-event probability. -/
theorem integral_im_normalizedMinorResolventTrace_le_of_good {n : ℕ}
    (μ : Measure (UpperEntries n)) [IsProbabilityMeasure μ]
    (i : Fin n) (E η : ℝ) (hη : 0 < η) {bad : Set (UpperEntries n)}
    (hbad : MeasurableSet bad) {M : ℝ} (hM : 0 ≤ M)
    (hTrace : ∀ y ∉ bad, (traceResolvent y E η).im ≤ M) :
    (∫ y, (normalizedMinorResolventTrace y i E η).im ∂μ) ≤
      M + 2/((n : ℝ)*η) + μ.real bad/η := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hGood (y : UpperEntries n) (hy : y ∉ bad) :
      ‖(normalizedMinorResolventTrace y i E η).im‖ ≤ M + 2/((n : ℝ)*η) := by
    let m := normalizedMinorResolventTrace y i E η
    let t := traceResolvent y E η
    have hDiff := norm_traceResolvent_sub_active_le hn y {i} E η hη
    rw [← normalizedMinorResolventTrace_eq_activeTrace y i E η hη.ne',
      Finset.card_singleton, Nat.cast_one, mul_one, norm_sub_rev] at hDiff
    change ‖m-t‖ ≤ _ at hDiff
    have hIm := (Complex.im_le_norm (m-t)).trans hDiff
    rw [Complex.sub_im] at hIm
    rw [Real.norm_of_nonneg (im_normalizedMinorResolventTrace_nonneg y i E η hη)]
    change m.im ≤ _
    exact (sub_le_iff_le_add.mp hIm).trans (by linarith only [hTrace y hy])
  have hAll (y : UpperEntries n) : ‖(normalizedMinorResolventTrace y i E η).im‖ ≤ η⁻¹ :=
    (Complex.abs_im_le_norm _).trans (norm_normalizedMinorResolventTrace_le_inv_height y i E η hη)
  have hBound := norm_integral_le_good_bad (μ := μ) hbad
    (show 0 ≤ M + 2/((n : ℝ)*η) by positivity) hGood hAll
  rw [Real.norm_of_nonneg
    (integral_nonneg fun y => im_normalizedMinorResolventTrace_nonneg y i E η hη)] at hBound
  simpa only [measureReal_def, div_eq_mul_inv, mul_comm η⁻¹] using hBound

/-- If the bad-event probability is at most the height and the height is at
least the inverse matrix size, the expected minor trace has a uniform cap. -/
theorem integral_im_normalizedMinorResolventTrace_le_of_trace_near {n : ℕ}
    (μ : Measure (UpperEntries n)) [IsProbabilityMeasure μ]
    (i : Fin n) (E η : ℝ) (hη : 0 < η) (hNη : 1 ≤ (n : ℝ)*η)
    {bad : Set (UpperEntries n)} (hbad : MeasurableSet bad)
    (hp : μ.real bad ≤ η) {m : ℂ} {A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hM : m.im ≤ A) (hTrace : ∀ y ∉ bad, ‖traceResolvent y E η-m‖ ≤ R) :
    (∫ y, (normalizedMinorResolventTrace y i E η).im ∂μ) ≤ A + R + 3 := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hT (y : UpperEntries n) (hy : y ∉ bad) : (traceResolvent y E η).im ≤ A+R := by
    have hIm := (Complex.im_le_norm (traceResolvent y E η-m)).trans (hTrace y hy)
    rw [Complex.sub_im] at hIm
    linarith only [hIm,hM]
  have h := integral_im_normalizedMinorResolventTrace_le_of_good μ i E η hη hbad (add_nonneg hA hR) hT
  have hRank : 2/((n : ℝ)*η) ≤ 2 :=
    (div_le_iff₀ (mul_pos hN hη)).2 (by linarith only [hNη])
  have hProb : μ.real bad/η ≤ 1 := (div_le_one hη).2 hp
  linarith only [h, hRank, hProb]

end LevyProbe
