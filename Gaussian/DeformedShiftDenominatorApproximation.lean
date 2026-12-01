module

public import Gaussian.DeformedShiftDenominatorMean
public import Gaussian.DeformedShiftFreeStieltjes
public import Gaussian.DeformedShiftTraceReflection
import Gaussian.DiagonalResolventComplex
import Gaussian.ShiftExpectationBounds

/-! The exact cavity denominator mean and its native local-law error on either half-plane. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace LevyProbe

private theorem deformedShiftSchurDenominator_reflect_height {n : ℕ} (w : UpperEntries n)
    (i : Fin n) (E η : ℝ) :
    deformedShiftSchurDenominator w i E (-η) = conj (deformedShiftSchurDenominator w i E η) := by
  have h := diagonalResolventComplex_conj w i ((E : ℂ)+(η : ℂ)*Complex.I)
  have hD : diagonalResolvent w i E (-η) = conj (diagonalResolvent w i E η) := by
    simpa [diagonalResolventComplex,Complex.add_re,Complex.add_im,Complex.mul_im,Complex.mul_re] using h
  simp only [deformedShiftSchurDenominator,hD,map_neg,map_inv₀]

/-- The denominator ensemble mean is the bare diagonal denominator plus
(t) times the expected normalized minor trace at every nonreal point. -/
theorem integral_deformedShiftSchurDenominator_eq_minorMean_nonreal
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0) :
    (∫ w, deformedShiftSchurDenominator w i z.re z.im ∂gaussianFrom u t) =
      z-(symmetricFill u i i : ℂ)+(t : ℂ)*(∫ w, normalizedMinorResolventTrace w i z.re z.im ∂gaussianFrom u t) := by
  have hUpper (v : ℂ) (hv : 0 < v.im) :
      (∫ w, deformedShiftSchurDenominator w i v.re v.im ∂gaussianFrom u t) =
        v-(symmetricFill u i i : ℂ)+(t : ℂ)*(∫ w, normalizedMinorResolventTrace w i v.re v.im ∂gaussianFrom u t) := by
    simpa only [Complex.re_add_im] using integral_deformedShiftSchurDenominator_eq_minorMean u hu i ht v.re hv
  rcases lt_or_gt_of_ne hz with h | h
  · have hc : 0 < (conj z).im := by simpa only [Complex.conj_im,neg_pos] using h
    have hEq₁ (w : UpperEntries n) : deformedShiftSchurDenominator w i z.re z.im =
        conj (deformedShiftSchurDenominator w i (conj z).re (conj z).im) := by
      simpa only [Complex.conj_re,Complex.conj_im,neg_neg] using
        deformedShiftSchurDenominator_reflect_height w i z.re (-z.im)
    have hEq₂ (w : UpperEntries n) : normalizedMinorResolventTrace w i z.re z.im =
        conj (normalizedMinorResolventTrace w i (conj z).re (conj z).im) := by
      simpa only [Complex.conj_re,Complex.conj_im,neg_neg] using
        normalizedMinorResolventTrace_reflect_height w i z.re (neg_ne_zero.mpr hz)
    simp_rw [hEq₁,hEq₂,integral_conj,hUpper (conj z) hc,map_add,map_sub,map_mul,
      Complex.conj_conj,Complex.conj_ofReal]
  · exact hUpper z h

theorem norm_normalizedMinorResolventTrace_le_inv_abs_height {n : ℕ} (w : UpperEntries n)
    (i : Fin n) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    ‖normalizedMinorResolventTrace w i E η‖ ≤ |η|⁻¹ := by
  rcases lt_or_gt_of_ne hη with h | h
  · have hP : 0 < -η := neg_pos.mpr h
    have hR : normalizedMinorResolventTrace w i E η = conj (normalizedMinorResolventTrace w i E (-η)) := by
      simpa only [neg_neg] using normalizedMinorResolventTrace_reflect_height w i E hP.ne'
    rw [hR,Complex.norm_conj,abs_of_neg h]
    exact norm_normalizedMinorResolventTrace_le_inv_height w i E (-η) hP
  · rw [abs_of_pos h]
    exact norm_normalizedMinorResolventTrace_le_inv_height w i E η h

/-- The mean denominator replacement in LSY v4 (6.27) with a quantified
bad-event term. The deterministic reference denominator is in the same
units as the actual Gaussian deformation. -/
theorem norm_integral_deformedShiftSchurDenominator_sub_freeStieltjes_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0)
    {K : ℝ} (hK : 0 ≤ K) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G,
      ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
        K/((n : ℝ)*|z.im|)) :
    ‖(∫ w, deformedShiftSchurDenominator w i z.re z.im ∂gaussianFrom u t)-
      (z-(symmetricFill u i i : ℂ)+(t : ℂ)*deformedFreeStieltjesComplex u t z)‖ ≤
        t*(K/((n : ℝ)*|z.im|)+2/|z.im| *(gaussianFrom u t).real Gᶜ) := by
  let μ := gaussianFrom u t
  let m (w : UpperEntries n) := normalizedMinorResolventTrace w i z.re z.im
  let F := deformedFreeStieltjesComplex u t z
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have hm (w : UpperEntries n) : ‖m w‖ ≤ |z.im|⁻¹ :=
    norm_normalizedMinorResolventTrace_le_inv_abs_height w i z.re hz
  have hMeas : Measurable m := measurable_normalizedMinorResolventTrace i z.re hz
  have hmI : Integrable m μ := (integrable_const (|z.im|⁻¹)).mono' hMeas.aestronglyMeasurable (ae_of_all _ hm)
  have hF := norm_deformedFreeStieltjesComplex_le_inv_abs_height (Nat.zero_lt_of_lt i.isLt) u ht hz
  have hGlo (w : UpperEntries n) : ‖m w-F‖ ≤ 2/|z.im| := by
    refine (norm_sub_le _ _).trans ((add_le_add (hm w) hF).trans_eq ?_)
    ring
  have hc := integral_le_of_nonneg_of_good_event (μ := μ) ((hMeas.sub_const F).norm) (fun _ => norm_nonneg _)
    hG (by positivity : 0 ≤ K/((n : ℝ)*|z.im|)) hLocal hGlo
  rw [integral_deformedShiftSchurDenominator_eq_minorMean_nonreal u hu i ht hz,add_sub_add_left_eq_sub,← mul_sub]
  change ‖(t : ℂ)*((∫ w, m w ∂μ)-F)‖ ≤ _
  have hCenter : (∫ w, m w ∂μ)-F = ∫ w, m w-F ∂μ := by
    rw [integral_sub hmI (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [hCenter,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hc) ht

end LevyProbe
