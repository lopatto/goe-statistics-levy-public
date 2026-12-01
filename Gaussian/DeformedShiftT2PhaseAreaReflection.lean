module

public import Gaussian.DeformedShiftT2PhaseAreaHolomorphy
import Gaussian.DiagonalResolventComplex
import Gaussian.GOEConditioning
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The true phase replacement reflects with the opposite characteristic
frequency, before applying the two signed outer contour bounds. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace LevyProbe

/-- The scalar outer phase remainder after inserting the full inner
deletion Helffer–Sjöstrand integral. -/
def deformedShiftT2PhaseRemainder {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (f χ : ℝ → ℝ) (s : ℝ) (z : ℂ) : ℂ :=
  deformedShiftT2PhaseCovarianceComplex (gaussianFrom u t) f s z/
    (1-deformedShiftExpectedSchurResponse u t z)-
      deformedShiftT2SolvedFullArea u t f χ s z

theorem differentiableOn_deformedShiftT2PhaseRemainder
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    {t : ℝ} (ht : 0 ≤ t) (s : ℝ)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfS : HasCompactSupport f) (hχS : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) :
    DifferentiableOn ℂ (deformedShiftT2PhaseRemainder u t f χ s)
      {z : ℂ | z.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t z ≠ 0} := by
  let S := {z : ℂ | z.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t z ≠ 0}
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hST : S ⊆ {z : ℂ | z.im ≠ 0} := fun _ hz => hz.1
  have hZ := (differentiableOn_deformedShiftT2PhaseCovarianceComplex μ hf.continuous.measurable s).mono hST
  have hQ := (differentiableOn_deformedShiftExpectedSchurResponse u hu ht).mono hST
  have hQ' : DifferentiableOn ℂ (fun z => 1-deformedShiftExpectedSchurResponse u t z) S :=
    (differentiableOn_const _).sub hQ
  exact (hZ.div hQ' (fun z (hz : z ∈ S) => hz.2)).sub
    (differentiableOn_deformedShiftT2SolvedFullArea u hu ht s hf hχ hfS hχS he hflat heven)

private theorem deformedShiftT2FullInner_conj_of_test
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    {t : ℝ} (ht : 0 ≤ t) (s : ℝ)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfS : HasCompactSupport f) (hχS : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) (i : Fin n) {z : ℂ} (hz : z.im ≠ 0) :
    deformedShiftT2FullInner u t f χ i s (conj z) =
      conj (deformedShiftT2FullInner u t f χ i (-s) z) := by
  have hz' : (conj z).im ≠ 0 := by simpa only [Complex.conj_im,neg_ne_zero] using hz
  rw [deformedShiftT2FullInner_eq_delete_statistic u hu i ht hz' s hf hχ hfS hχS he hflat heven,
    deformedShiftT2FullInner_eq_delete_statistic u hu i ht hz (-s) hf hχ hfS hχS he hflat heven,
    map_mul,Complex.conj_ofReal,← integral_conj]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    have hP : conj (deformedShiftMinorPhase (gaussianFrom u t) f i (-s) w) =
        deformedShiftMinorPhase (gaussianFrom u t) f i s w := by
      simp only [deformedShiftMinorPhase,conj_shiftSpectralPhase,neg_neg]
    have hA := diagonalResolventComplex_conj w i z
    unfold diagonalResolventComplex at hA
    simp only [deformedShiftT2OuterWeight,deformedShiftSchurDenominator,hA,map_mul,map_sub,map_neg,
      map_inv₀,Complex.conj_ofReal,deformedShiftMeanSchurDenominator_conj,hP]

/-- Both spectral signs of the actual T2 phase remainder obey the exact
frequency-reversing conjugacy. -/
theorem deformedShiftT2PhaseRemainder_conj
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    {t : ℝ} (ht : 0 ≤ t) (s : ℝ)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfS : HasCompactSupport f) (hχS : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) {z : ℂ} (hz : z.im ≠ 0) :
    deformedShiftT2PhaseRemainder u t f χ s (conj z) =
      conj (deformedShiftT2PhaseRemainder u t f χ (-s) z) := by
  have hJ (i : Fin n) := deformedShiftT2FullInner_conj_of_test u hu ht s hf hχ hfS hχS he hflat heven i hz
  have hQ : deformedShiftExpectedSchurResponse u t (conj z) =
      conj (deformedShiftExpectedSchurResponse u t z) := by
    simp only [deformedShiftExpectedSchurResponse,deformedShiftMeanSchurDenominator_conj,map_mul,
      map_sum,map_div₀,map_inv₀,map_pow,Complex.conj_ofReal,Complex.conj_natCast]
  unfold deformedShiftT2PhaseRemainder deformedShiftT2SolvedFullArea
  simp only [hQ,hJ,deformedShiftT2PhaseCovarianceComplex_conj,
    deformedShiftMeanSchurDenominator_conj,map_mul,map_div₀,map_sub,map_sum,map_pow,map_one,map_neg,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,neg_mul,neg_neg,mul_neg]

end LevyProbe
