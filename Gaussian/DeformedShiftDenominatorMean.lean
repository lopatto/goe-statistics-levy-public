module

public import Gaussian.DeformedShiftDenominatorBounds

/-! The exact ensemble mean and centering of the true Schur denominator. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- The diagonal increment and the off-diagonal quadratic fluctuation both
have zero expectation under the actual Gaussian deformation. -/
theorem integral_deformedShiftSchurDenominator_eq_minorMean
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    (∫ w, deformedShiftSchurDenominator w i E η ∂gaussianFrom u t) =
      ((E : ℂ)+(η : ℂ)*Complex.I-(symmetricFill u i i : ℂ)) +
        (t : ℂ)*(∫ w, normalizedMinorResolventTrace w i E η ∂gaussianFrom u t) := by
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  let V := (E : ℂ)+(η : ℂ)*Complex.I-(symmetricFill u i i : ℂ)
  let m (w : UpperEntries n) := normalizedMinorResolventTrace w i E η
  let d (w : UpperEntries n) := (gaussianDiagonalIncrement u w i : ℂ)
  let Q (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ E η
  have hm : Integrable m μ := (integrable_const η⁻¹).mono'
    (measurable_normalizedMinorResolventTrace i E hη.ne').aestronglyMeasurable
    (ae_of_all _ fun w => norm_normalizedMinorResolventTrace_le_inv_height w i E η hη)
  have hd₂ : MemLp d 2 μ :=
    ((memLp_gaussianFrom_coordinate u t (rowUpperIndex i i) (by norm_num)).sub
      (memLp_const (symmetricFill u i i))).ofReal
  have hd := hd₂.integrable (by norm_num)
  have hQ : Integrable Q μ := (memLp_gaussianSchurFluctuation u t i ∅ E η hη).integrable (by norm_num)
  have hd₀ : (∫ w, d w ∂μ) = 0 := by
    simpa only [mul_one] using (integral_mul_gaussianDiagonalIncrement_minor_eq_zero u i t
      (T := fun _ => 1) measurable_const (C := 1) (fun _ => norm_one.le))
  have hQ₀ : (∫ w, Q w ∂μ) = 0 := by
    simpa only [one_mul] using (integral_mul_gaussianSchurFluctuation_eq_zero u hu ht i ∅ E η hη.ne'
      (fun _ => 1) measurable_const (by simpa only [one_mul] using hQ))
  have hVm : Integrable (fun w => V+(t : ℂ)*m w) μ := (integrable_const V).add (hm.const_mul (t : ℂ))
  have hMinus : Integrable (fun w => V+(t : ℂ)*m w-d w) μ := hVm.sub hd
  change (∫ w, deformedShiftSchurDenominator w i E η ∂μ) = V+(t : ℂ)*(∫ w, m w ∂μ)
  simp_rw [deformedShiftSchurDenominator_eq_minor_add_fluctuation u _ i t E hη.ne']
  change (∫ w, V+(t : ℂ)*m w-d w+Q w ∂μ) = _
  rw [integral_add hMinus hQ, integral_sub hVm hd,integral_add (integrable_const V) (hm.const_mul (t : ℂ)),
    integral_const_mul,integral_const,probReal_univ,one_smul,hd₀,hQ₀,sub_zero,add_zero]

/-- The centered denominator separates the centered minor trace, the removed
diagonal increment, and the exactly centered Gaussian row quadratic. -/
theorem centered_deformedShiftSchurDenominator_eq
    {n : ℕ} (u w : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    deformedShiftSchurDenominator w i E η -
      (∫ v, deformedShiftSchurDenominator v i E η ∂gaussianFrom u t) =
        (t : ℂ)*(normalizedMinorResolventTrace w i E η -
          (∫ v, normalizedMinorResolventTrace v i E η ∂gaussianFrom u t)) -
        (gaussianDiagonalIncrement u w i : ℂ) + gaussianSchurFluctuation w t i ∅ E η := by
  rw [deformedShiftSchurDenominator_eq_minor_add_fluctuation u w i t E hη.ne',
    integral_deformedShiftSchurDenominator_eq_minorMean u hu i ht E hη]
  ring

end LevyProbe
