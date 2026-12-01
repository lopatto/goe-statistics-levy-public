module

public import Gaussian.DeformedShiftT1PhaseExpansion
public import Gaussian.DeformedShiftT1TraceReplace
import Gaussian.GOEConditioning

/-! The true T1 covariance error is the sum of the true minor-to-full
replacement and the two signed Schur denominator errors. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- The T1 contribution at one site is the full trace covariance times
the expected inverse-square denominator, with explicit error terms. -/
theorem norm_integral_minorPhase_centered_diagonalResolvent_sub_T1_main_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (s : ℝ) :
    let μ := gaussianFrom u t
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let a := ∫ w, A w ∂μ
    let G (w : UpperEntries n) := diagonalResolvent w i z.re z.im
    let m (w : UpperEntries n) := traceResolvent w z.re z.im
    let D (w : UpperEntries n) := A w-a
    let R (w : UpperEntries n) := D w^3/(a^3*A w)
    let J := deformedShiftDeletionTrace i z
    let Δ := deformedShiftDeletionStatistic μ f i
    let W := shiftSpectralPhase μ f s
    let P := deformedShiftMinorPhase μ f i s
    let U (w : UpperEntries n) := deformedShiftT1Tilt μ f i s (zeroSites w {i})
    ‖(∫ w, P w*(G w-(∫ v, G v ∂μ)) ∂μ)-
      ((t : ℂ)/a^2)*(∫ w, W w*(m w-(∫ v, m v ∂μ)) ∂μ)‖ ≤
      (t/‖a‖^2)*(Real.sqrt (∫ w, ‖J w-(∫ v, J v ∂μ)‖^2 ∂μ)/(n : ℝ)+
        |s| *Real.sqrt (∫ w, (Δ w)^2 ∂μ)*Real.sqrt (∫ w, ‖m w-(∫ v, m v ∂μ)‖^2 ∂μ))+
        ‖∫ w, U w*D w^2 ∂μ‖/‖a‖^3+‖∫ w, U w*R w ∂μ‖ := by
  intro μ A a G m D R J Δ W P U
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let b (w : UpperEntries n) := normalizedMinorResolventTrace w i z.re z.im
  let X := ∫ w, P w*(b w-(∫ v, b v ∂μ)) ∂μ
  let Y := ∫ w, W w*(m w-(∫ v, m v ∂μ)) ∂μ
  let Q := ∫ w, U w*D w^2 ∂μ
  let S := ∫ w, U w*R w ∂μ
  have hExp := integral_minorPhase_centered_diagonalResolvent_eq_native_T1 u hu i ht z.re hz hf s
  change (∫ w, P w*(G w-(∫ v, G v ∂μ)) ∂μ) = ((t : ℂ)/a^2)*X-Q/a^3+S at hExp
  have hReplace := norm_integral_minorPhase_centeredMinorTrace_sub_full_le (μ := μ) hf hM i s hz
  change ‖X-Y‖ ≤ _ at hReplace
  rw [hExp,show ((t : ℂ)/a^2)*X-Q/a^3+S-((t : ℂ)/a^2)*Y =
    ((t : ℂ)/a^2)*(X-Y)-Q/a^3+S by ring]
  calc
    _ ≤ ‖((t : ℂ)/a^2)*(X-Y)‖+‖Q/a^3‖+‖S‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := by
      rw [norm_mul,norm_div,norm_div,norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hReplace (by positivity)) le_rfl) le_rfl

end LevyProbe
