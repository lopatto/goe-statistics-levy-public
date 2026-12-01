module

public import Gaussian.DeformedShiftSchurSquareBounds
public import Gaussian.SchurFluctuationAveragingCavityMoments
public import Gaussian.SchurFluctuationAveragingTrace
public import Gaussian.SchurWickConditioning

/-! Exact conditional variance and Ward bound for the deformed deletion response. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators Matrix

namespace LevyProbe

/-- The source (B_j) response centered at its conditional Gaussian mean. -/
def deformedShiftSchurTraceResponseCentered {n : ℕ} (w : UpperEntries n)
    (i : Fin n) (t E η : ℝ) : ℂ :=
  deformedShiftSchurTraceResponse w i E η -
    ((t/(n : ℝ) : ℝ) : ℂ)*(minorResolvent w i E η * minorResolvent w i E η).trace

private theorem minor_square_frobenius_global {n : ℕ} (w : UpperEntries n)
    (i : Fin n) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    squaredFrobenius (minorResolvent w i E η * minorResolvent w i E η) ≤
      (n : ℝ)*η⁻¹^4 := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hEq : (minorResolvent w i E η).trace.im =
      (n : ℝ)*(normalizedMinorResolventTrace w i E η).im := by
    rw [normalizedMinorResolventTrace, ← Complex.ofReal_natCast, Complex.div_ofReal_im]
    field_simp [hN.ne']
  have hTrace := (Complex.im_le_norm (normalizedMinorResolventTrace w i E η)).trans
    (norm_normalizedMinorResolventTrace_le_inv_height w i E η hη)
  calc
    _ ≤ (minorResolvent w i E η).trace.im * η⁻¹^3 :=
      squaredFrobenius_minorResolvent_square_le_im_trace w i E hη
    _ ≤ ((n : ℝ)*η⁻¹)*η⁻¹^3 := by
      rw [hEq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTrace hN.le) (by positivity)
    _ = _ := by ring

/-- The squared centered response has the exact conditional Wick variance
`2(t/n)^2` times the squared cavity Frobenius norm. Its integrability
follows from the reciprocal-height operator bound. -/
theorem integral_norm_sq_deformedShiftSchurTraceResponseCentered_eq_frobenius
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    let μ := gaussianFrom u t
    let B (w : UpperEntries n) := deformedShiftSchurTraceResponseCentered w i t E η
    Integrable (fun w => ‖B w‖^2) μ ∧
      (∫ w, ‖B w‖^2 ∂μ) = 2*(t/(n : ℝ))^2 *
        ∫ w, squaredFrobenius (minorResolvent w i E η * minorResolvent w i E η) ∂μ := by
  intro μ B
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  let J := {j : Fin n // j ≠ i}
  let D (w : UpperEntries n) := minorResolvent w i E η * minorResolvent w i E η
  let K (w : UpperEntries n) := squaredFrobenius (D w)
  have hD (j k : J) : Measurable (fun w => D w j k) := by
    simp only [D, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ =>
      (measurable_minorResolvent_apply i j l E hη.ne').mul
        (measurable_minorResolvent_apply i l k E hη.ne')
  have hDmask (w : UpperEntries n) : D (zeroSites w {i}) = D w := by
    simp only [D, minorResolvent_zeroSites_singleton]
  have hDsym (w : UpperEntries n) (j k : J) : D w j k = D w k j := by
    have hT : (D w)ᵀ = D w := by
      simp only [D, Matrix.transpose_mul, transpose_minorResolvent_eq_self w i E hη]
    exact congrArg (fun M : Matrix J J ℂ => M k j) hT
  have hK₀ (w : UpperEntries n) : 0 ≤ K w := squaredFrobenius_nonneg (D w)
  have hKm : Measurable K := by
    unfold K squaredFrobenius
    exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ => (hD j k).norm.pow_const 2
  have hKInt : Integrable K μ := (integrable_const ((n : ℝ)*η⁻¹^4)).mono'
    hKm.aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (hK₀ w)]
      exact minor_square_frobenius_global w i E hη)
  have hK' : Integrable (fun w => (Real.sqrt (∑ j, ∑ k, ‖D (zeroSites w {i}) j k‖^2))^2) μ := by
    have hEq (w : UpperEntries n) :
        (Real.sqrt (∑ j, ∑ k, ‖D (zeroSites w {i}) j k‖^2))^2 = K w := by
      rw [hDmask]
      change (Real.sqrt (squaredFrobenius (D w)))^2 = squaredFrobenius (D w)
      exact Real.sq_sqrt (squaredFrobenius_nonneg (D w))
    simp_rw [hEq]
    exact hKInt
  have hInt := (integrable_norm_pow_gaussianMinorRowCentered_and_integral_le
    u hu i ht D hD (k := 2) (by omega) hK').1
  have hEq (w : UpperEntries n) :
      realRowQuadraticForm (D (zeroSites w {i})) (fun j => symmetricFill w i j) -
        ((t/(n : ℝ) : ℝ) : ℂ)*(D (zeroSites w {i})).trace = B w := by
    rw [hDmask]
    change realRowQuadraticForm (D w) (fun j => symmetricFill w i j) -
      ((t/(n : ℝ) : ℝ) : ℂ)*(D w).trace =
      deformedShiftSchurTraceResponse w i E η-((t/(n : ℝ) : ℝ) : ℂ)*(D w).trace
    rw [deformedShiftSchurTraceResponse_eq_realRowQuadraticForm w i E hη]
    congr 2
    funext j
    simp only [symmetricFill, min_comm, max_comm]
  have hWick := integral_norm_sq_gaussianMinorRowCentered_eq_frobenius u hu i ht D hD hDsym hInt
  refine ⟨?_,?_⟩
  · simpa only [hEq] using hInt
  · dsimp only at hWick
    simp_rw [hEq, hDmask] at hWick
    exact hWick

/-- With the untilted expected minor density bound, the source variance
estimate has size `2t^2/(nη^3)`. -/
theorem integral_norm_sq_deformedShiftSchurTraceResponseCentered_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (E : ℝ) {η : ℝ} (hη : 0 < η)
    {M : ℝ} (hM : (∫ w, (normalizedMinorResolventTrace w i E η).im ∂gaussianFrom u t) ≤ M) :
    (∫ w, ‖deformedShiftSchurTraceResponseCentered w i t E η‖^2 ∂gaussianFrom u t) ≤
      (2*t^2/(n : ℝ))*η⁻¹^3*M := by
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  let A (w : UpperEntries n) := squaredFrobenius
    (minorResolvent w i E η * minorResolvent w i E η)
  let X (w : UpperEntries n) := (normalizedMinorResolventTrace w i E η).im
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hX₀ (w : UpperEntries n) : 0 ≤ X w := im_normalizedMinorResolventTrace_nonneg w i E η hη
  have hXm : Measurable X := by
    apply Complex.continuous_im.measurable.comp
    unfold normalizedMinorResolventTrace Matrix.trace
    exact (Finset.measurable_sum _ fun j _ => measurable_minorResolvent_apply i j j E hη.ne').div_const _
  have hXInt : Integrable X μ := (integrable_const η⁻¹).mono' hXm.aestronglyMeasurable
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (hX₀ w)]
      exact (Complex.im_le_norm _).trans (norm_normalizedMinorResolventTrace_le_inv_height w i E η hη))
  have hAm : Measurable A := by
    unfold A squaredFrobenius
    refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ => ?_
    apply (Measurable.norm ?_).pow_const
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ =>
      (measurable_minorResolvent_apply i j l E hη.ne').mul
        (measurable_minorResolvent_apply i l k E hη.ne')
  have hAI : Integrable A μ := (integrable_const ((n:ℝ)*η⁻¹^4)).mono' hAm.aestronglyMeasurable
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (squaredFrobenius_nonneg _)]
      exact minor_square_frobenius_global w i E hη)
  have hB (w : UpperEntries n) : A w ≤ ((n:ℝ)*η⁻¹^3)*X w := by
    have hEq : (minorResolvent w i E η).trace.im = (n : ℝ)*X w := by
      change _ = (n : ℝ)*(normalizedMinorResolventTrace w i E η).im
      rw [normalizedMinorResolventTrace, ← Complex.ofReal_natCast, Complex.div_ofReal_im]
      field_simp [hN.ne']
    refine (squaredFrobenius_minorResolvent_square_le_im_trace w i E hη).trans_eq ?_
    rw [hEq]
    ring
  have hInt : (∫ w, A w ∂μ) ≤ ((n:ℝ)*η⁻¹^3)*M := by
    calc
      _ ≤ ∫ w, ((n:ℝ)*η⁻¹^3)*X w ∂μ := integral_mono hAI (hXInt.const_mul _) hB
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hM (by positivity)
  rw [(integral_norm_sq_deformedShiftSchurTraceResponseCentered_eq_frobenius u hu i ht E hη).2]
  refine (mul_le_mul_of_nonneg_left hInt (by positivity)).trans_eq ?_
  field_simp [hN.ne']

end LevyProbe
