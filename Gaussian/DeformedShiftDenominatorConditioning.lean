module

public import Gaussian.DeformedShiftSchurDenominator
public import Gaussian.DeformedShiftDiagonalConditioning
public import Gaussian.DeformedShiftSchurConditioning
public import Gaussian.SchurFluctuationAveragingTrace

/-! The exact conditional first moment of the deformed Schur denominator. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace LevyProbe

/-- The denominator as a deterministic potential and conditional minor trace,
plus the two Gaussian fluctuations supported on the removed coordinates. -/
theorem deformedShiftSchurDenominator_eq_minor_add_fluctuation
    {n : ℕ} (u w : UpperEntries n) (i : Fin n) (t E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    deformedShiftSchurDenominator w i E η =
      ((E : ℂ)+(η : ℂ)*Complex.I-(symmetricFill u i i : ℂ)) +
        (t : ℂ)*normalizedMinorResolventTrace w i E η - (gaussianDiagonalIncrement u w i : ℂ) +
        gaussianSchurFluctuation w t i ∅ E η := by
  rw [deformedShiftSchurDenominator_eq_quadratic w i E hη,
    gaussianSchurFluctuation, excludedSchurCoefficient_empty w i E η hη,
    gaussianDiagonalIncrement, Complex.ofReal_sub, normalizedMinorResolventTrace,
    Complex.ofReal_div, Complex.ofReal_natCast]
  have hRow : (fun j : {a : Fin n // a ≠ i} => symmetricFill w j i) =
      fun j : {a : Fin n // a ≠ i} => symmetricFill w i j := by
    funext j
    simp only [symmetricFill, min_comm, max_comm]
  rw [hRow]
  ring

private theorem integrable_normalizedMinorResolventTrace {n : ℕ} (u : UpperEntries n)
    (i : Fin n) (t E : ℝ) {η : ℝ} (hη : 0 < η) :
    Integrable (fun w => normalizedMinorResolventTrace w i E η) (gaussianFrom u t) := by
  have hM : Measurable (fun w : UpperEntries n => normalizedMinorResolventTrace w i E η) := by
    unfold normalizedMinorResolventTrace Matrix.trace Matrix.diag
    exact (Finset.measurable_fun_sum _ fun j _ => (measurable_minorResolvent_apply i j j E hη.ne')).div_const _
  let _ : IsProbabilityMeasure (gaussianFrom u t) := by
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  exact (integrable_const η⁻¹).mono' hM.aestronglyMeasurable
    (ae_of_all _ fun w => norm_normalizedMinorResolventTrace_le_inv_height w i E η hη)

/-- The tilted mean of the centered denominator is the tilted mean of the
centered minor trace times the deformation time. This is the leading
conditional expectation in LSY v4 (6.57)–(6.62). -/
theorem integral_mul_centered_deformedShiftSchurDenominator_eq_minor
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (E : ℝ) {η : ℝ} (hη : 0 < η)
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : ∀ w, ‖T w‖ ≤ C) :
    let μ := gaussianFrom u t
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i E η
    let m (w : UpperEntries n) := normalizedMinorResolventTrace w i E η
    (∫ w, T (zeroSites w {i})*(A w-(∫ v, A v ∂μ)) ∂μ) =
      (t : ℂ)*(∫ w, T (zeroSites w {i})*(m w-(∫ v, m v ∂μ)) ∂μ) := by
  intro μ A m
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  let P (w : UpperEntries n) := T (zeroSites w {i})
  let V := (E : ℂ)+(η : ℂ)*Complex.I-(symmetricFill u i i : ℂ)
  let d (w : UpperEntries n) := (gaussianDiagonalIncrement u w i : ℂ)
  let Q (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ E η
  have hP : Measurable P := hT.comp (measurable_zeroSites {i})
  have hPC (w : UpperEntries n) : ‖P w‖ ≤ C := hC _
  have hm : Integrable m μ := integrable_normalizedMinorResolventTrace u i t E hη
  have hd₂ : MemLp d 2 μ :=
    ((memLp_gaussianFrom_coordinate u t (rowUpperIndex i i) (by norm_num)).sub
      (memLp_const (symmetricFill u i i))).ofReal
  have hd := hd₂.integrable (by norm_num)
  have hQ : Integrable Q μ := (memLp_gaussianSchurFluctuation u t i ∅ E η hη).integrable (by norm_num)
  have hEq (w : UpperEntries n) : A w = V+(t : ℂ)*m w-d w+Q w :=
    deformedShiftSchurDenominator_eq_minor_add_fluctuation u w i t E hη.ne'
  have hdTilt : (∫ w, P w*d w ∂μ) = 0 := by
    simp_rw [mul_comm (P _) (d _)]
    exact integral_mul_gaussianDiagonalIncrement_minor_eq_zero u i t hT hC
  have hQTilt : (∫ w, P w*Q w ∂μ) = 0 :=
    integral_mul_gaussianSchurFluctuation_eq_zero u hu ht i ∅ E η hη.ne' T hT
      (hQ.bdd_mul hP.aestronglyMeasurable (ae_of_all _ hPC))
  have hd₀ : (∫ w, d w ∂μ) = 0 := by
    simpa only [mul_one] using (integral_mul_gaussianDiagonalIncrement_minor_eq_zero u i t
      (T := fun _ => 1) measurable_const (C := 1) (fun _ => norm_one.le))
  have hQ₀ : (∫ w, Q w ∂μ) = 0 := by
    simpa only [one_mul] using (integral_mul_gaussianSchurFluctuation_eq_zero u hu ht i ∅ E η hη.ne'
      (fun _ => 1) measurable_const (by simpa only [one_mul] using hQ))
  have hA : (∫ w, A w ∂μ) = V+(t : ℂ)*(∫ w, m w ∂μ) := by
    have hVm : Integrable (fun w => V+(t : ℂ)*m w) μ := (integrable_const V).add (hm.const_mul (t : ℂ))
    have hMinus : Integrable (fun w => V+(t : ℂ)*m w-d w) μ := hVm.sub hd
    simp_rw [hEq]
    rw [integral_add hMinus hQ, integral_sub hVm hd,
      integral_add (integrable_const V) (hm.const_mul (t : ℂ)), integral_const_mul, integral_const,
      probReal_univ, one_smul, hd₀, hQ₀, sub_zero, add_zero]
  have hM' : Integrable (fun w => P w*(m w-(∫ v, m v ∂μ))) μ :=
    (hm.sub (integrable_const _)).bdd_mul hP.aestronglyMeasurable (ae_of_all _ hPC)
  have hD' : Integrable (fun w => P w*d w) μ :=
    hd.bdd_mul hP.aestronglyMeasurable (ae_of_all _ hPC)
  have hQ' : Integrable (fun w => P w*Q w) μ :=
    hQ.bdd_mul hP.aestronglyMeasurable (ae_of_all _ hPC)
  have hCenter (w : UpperEntries n) : P w*(A w-(∫ v, A v ∂μ)) =
      (t : ℂ)*(P w*(m w-(∫ v, m v ∂μ)))-P w*d w+P w*Q w := by
    rw [hEq w, hA]
    ring
  change (∫ w, P w*(A w-(∫ v, A v ∂μ)) ∂μ) =
    (t : ℂ)*(∫ w, P w*(m w-(∫ v, m v ∂μ)) ∂μ)
  have hMminus : Integrable (fun w => (t : ℂ)*(P w*(m w-(∫ v, m v ∂μ)))-P w*d w) μ :=
    (hM'.const_mul (t : ℂ)).sub hD'
  simp_rw [hCenter]
  rw [integral_add hMminus hQ', integral_sub (hM'.const_mul (t : ℂ)) hD',
    integral_const_mul, hdTilt, hQTilt, sub_zero, add_zero]

end LevyProbe
