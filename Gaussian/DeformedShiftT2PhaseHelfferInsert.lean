module

public import Gaussian.DeformedShiftWeightedDeletionHelffer
public import Gaussian.DeformedShiftMinorPhase
public import Gaussian.DeformedShiftSchurHigherIntegrability
import Gaussian.GOEConditioning

/-! The true T2 linear term has its second spectral integral, with the
actual unbounded but integrable centered Schur denominator weight. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

/-- The actual centered full-minus-minor phase difference has the positive
`1/(2π)` Helffer–Sjöstrand coefficient in the T2 linear term. -/
theorem integral_minorPhase_mul_centeredSchur_mul_deletionStatistic_eq_helffer
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0) (s : ℝ)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfS : HasCompactSupport f) (hχS : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hχ₁ : ∀ y ∈ Ioo (-e) e, χ y = 1) (heven : ∀ y, χ (-y) = χ y) :
    let μ := gaussianFrom u t
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let D (w : UpperEntries n) := A w-(∫ v, A v ∂μ)
    let W (w : UpperEntries n) := deformedShiftMinorPhase μ f i s w*D w
    let Δ := deformedShiftDeletionStatistic μ f i
    let Q (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2*
      deformedShiftComplexDeletionCovariance μ i W ((p.1 : ℂ)+(p.2 : ℂ)*Complex.I)
    Integrable Q ∧
      (∫ w, W w*Complex.ofReal (Δ w) ∂μ) = (Complex.ofReal (2*Real.pi))⁻¹*(∫ p, Q p) := by
  intro μ A D W Δ Q
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hAm : Measurable A := ((continuous_resolventEntry i i z.re z.im hz).measurable.inv).neg
  have hDm : Measurable D := hAm.sub_const _
  have hPm := measurable_deformedShiftMinorPhase μ hf.continuous.measurable i s
  have hW : Measurable W := hPm.mul hDm
  have hD : Integrable D μ :=
    ((memLp_deformedShiftSchurDenominator_nat_of_ne u hu i ht hz (k := 2) (by decide)).sub
      (memLp_const _)).integrable (by norm_num)
  have hWI : Integrable W μ :=
    hD.bdd_mul hPm.aestronglyMeasurable (ae_of_all _ fun w => (norm_deformedShiftMinorPhase μ f i s w).le)
  have h := integral_helfferDbarTwice_mul_deformedShiftComplexDeletionCovariance_of_integrable_weight
    i hW hWI hf hχ hfS hχS he hχ₁ heven
  refine ⟨h.1,?_⟩
  rw [h.2,← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)),one_mul]

end LevyProbe
