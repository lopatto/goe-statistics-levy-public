module

public import Gaussian.DeformedShiftHolomorphicCovariance
public import Gaussian.DeformedShiftDenominatorMean
public import Gaussian.DeformedShiftDenominatorStability
import Gaussian.GOEConditioning
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The true expected denominator and its site-averaged stability factor
are holomorphic at nonreal spectral parameters. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace LevyProbe

/-- The ensemble-expected denominator in the full complex spectral variable. -/
def deformedShiftMeanSchurDenominator {n : ℕ} (u : UpperEntries n) (i : Fin n)
    (t : ℝ) (z : ℂ) : ℂ :=
  ∫ w, deformedShiftSchurDenominator w i z.re z.im ∂gaussianFrom u t

/-- Reflection preserves the actual ensemble mean of the Schur denominator. -/
theorem deformedShiftMeanSchurDenominator_conj {n : ℕ} (u : UpperEntries n) (i : Fin n)
    (t : ℝ) (z : ℂ) :
    deformedShiftMeanSchurDenominator u i t (conj z) = conj (deformedShiftMeanSchurDenominator u i t z) := by
  have h (w : UpperEntries n) :
      deformedShiftSchurDenominator w i (conj z).re (conj z).im =
        conj (deformedShiftSchurDenominator w i z.re z.im) := by
    change -(diagonalResolventComplex w i (conj z))⁻¹ = conj (-(diagonalResolventComplex w i z)⁻¹)
    rw [diagonalResolventComplex_conj,map_neg,map_inv₀]
  unfold deformedShiftMeanSchurDenominator
  simp_rw [h]
  exact integral_conj

/-- The expected denominator is nonzero throughout the nonreal plane,
with the same absolute-height bound as the sample denominator. -/
theorem abs_im_le_norm_deformedShiftMeanSchurDenominator
    {n : ℕ} (u : UpperEntries n) (i : Fin n) (t : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    |z.im| ≤ ‖deformedShiftMeanSchurDenominator u i t z‖ := by
  have hu (q : ℂ) (hq : 0 < q.im) : q.im ≤ ‖deformedShiftMeanSchurDenominator u i t q‖ :=
    (le_im_integral_deformedShiftSchurDenominator u i t q.re hq).trans (Complex.im_le_norm _)
  rcases lt_or_gt_of_ne hz with h | h
  · have hc : 0 < (conj z).im := by simpa only [Complex.conj_im,neg_pos] using h
    simpa only [Complex.conj_im,deformedShiftMeanSchurDenominator_conj,Complex.norm_conj,
      abs_of_neg h] using hu (conj z) hc
  · simpa only [abs_of_pos h] using hu z h

/-- Under a deterministic diagonal start, the exact expected denominator
is holomorphic by the physical cavity mean identity. -/
theorem differentiableOn_deformedShiftMeanSchurDenominator
    {n : ℕ} (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    DifferentiableOn ℂ (deformedShiftMeanSchurDenominator u i t) {z : ℂ | z.im ≠ 0} := by
  let μ := gaussianFrom u t
  let F (z : ℂ) (w : UpperEntries n) := normalizedMinorResolventTrace w i z.re z.im
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hM (z : ℂ) (hz : z.im ≠ 0) : Measurable (F z) := measurable_normalizedMinorResolventTrace i z.re hz
  have hD (w : UpperEntries n) (z : ℂ) (hz : z.im ≠ 0) :
      DifferentiableAt ℂ (fun q => F q w) z :=
    (hasDerivAt_normalizedMinorResolventTrace_complex w i hz).differentiableAt
  have hB (w : UpperEntries n) (z : ℂ) (hz : z.im ≠ 0) : ‖F z w‖ ≤ 1/|z.im| := by
    simpa only [one_div] using norm_normalizedMinorResolventTrace_le_inv_abs_height w i z.re hz
  have h := differentiableOn_integral_mul_nonreal_of_integrable_weight (μ := μ)
    (W := fun _ => (1:ℂ)) measurable_const (integrable_const _) hM hD (by norm_num) hB
  have hI : DifferentiableOn ℂ (fun z => ∫ w, F z w ∂μ) {z : ℂ | z.im ≠ 0} := by
    simpa only [one_mul] using h
  refine ((differentiableOn_id.sub_const (symmetricFill u i i : ℂ)).add
    (hI.const_mul (t : ℂ))).congr ?_
  intro z hz
  exact integral_deformedShiftSchurDenominator_eq_minorMean_nonreal u hu i ht hz

/-- The true expected inverse-square coefficient before subtracting it
from one in the native loop stability factor. -/
def deformedShiftExpectedSchurResponse {n : ℕ} (u : UpperEntries n) (t : ℝ) (z : ℂ) : ℂ :=
  ((t : ℂ)/(n : ℂ))*∑ i, (deformedShiftMeanSchurDenominator u i t z)⁻¹^2

theorem differentiableOn_deformedShiftExpectedSchurResponse
    {n : ℕ} (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    DifferentiableOn ℂ (deformedShiftExpectedSchurResponse u t) {z : ℂ | z.im ≠ 0} := by
  unfold deformedShiftExpectedSchurResponse
  apply DifferentiableOn.const_mul
  exact DifferentiableOn.fun_sum (fun i _ =>
    ((differentiableOn_deformedShiftMeanSchurDenominator u hu i ht).inv (fun z hz =>
      norm_pos_iff.mp ((abs_pos.mpr hz).trans_le
        (abs_im_le_norm_deformedShiftMeanSchurDenominator u i t hz)))).pow 2)

end LevyProbe
