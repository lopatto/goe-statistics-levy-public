module

public import Gaussian.GOECharacteristicCovariance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Reflection of the GOE covariance estimate to the lower half-plane. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace LevyProbe

/-- Reflecting the height conjugates the scalar spectral pole. -/
theorem helfferScalarResolvent_neg_height (a E η : ℝ) :
    helfferScalarResolvent a E (-η) = conj (helfferScalarResolvent a E η) := by
  simp only [helfferScalarResolvent, Complex.ofReal_neg, map_inv₀, map_sub, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  congr 1
  ring

private theorem trace_resolventMatrix_neg_height {n : ℕ} (w : UpperEntries n) (E η : ℝ) :
    Matrix.trace (resolventMatrix w E (-η)) = conj (Matrix.trace (resolventMatrix w E η)) := by
  simp only [trace_resolventMatrix_eq_sum_helfferScalarResolvent, helfferScalarResolvent_neg_height,
    map_sum]

/-- Reflecting the spectral height conjugates the covariance with the
conjugated test. -/
theorem shiftResolventCovariance_neg_height {n : ℕ} (μ : Measure (UpperEntries n))
    (W : UpperEntries n → ℂ) (E η : ℝ) :
    shiftResolventCovariance μ W E (-η) =
      conj (shiftResolventCovariance μ (fun w => conj (W w)) E η) := by
  unfold shiftResolventCovariance
  rw [map_sub, map_mul]
  simp_rw [← integral_conj, map_mul, Complex.conj_conj, ← trace_resolventMatrix_neg_height]

/-- Conjugating the exponential spectral weight reverses the characteristic frequency. -/
theorem conj_shiftSpectralPhase {n : ℕ} (μ : Measure (UpperEntries n))
    (f : ℝ → ℝ) (s : ℝ) (w : UpperEntries n) :
    conj (shiftSpectralPhase μ f s w) = shiftSpectralPhase μ f (-s) w := by
  simp only [shiftSpectralPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, neg_mul, Complex.ofReal_neg]
  congr 1
  ring

/-- The lower-half-plane covariance residual is the upper-half-plane residual
at the opposite characteristic frequency. -/
theorem norm_shiftResolventCovariance_spectralPhase_sub_main_neg_height
    {n : ℕ} (μ : Measure (UpperEntries n)) (f : ℝ → ℝ) (E η s : ℝ) (b q : ℂ) :
    let ψ := charFun (μ.map (centeredShiftSpectralStatistic μ f))
    ‖shiftResolventCovariance μ (shiftSpectralPhase μ f s) E (-η) -
      ((2 * Complex.I * (s : ℂ)) / conj b) * ψ s * conj q‖ =
    ‖shiftResolventCovariance μ (shiftSpectralPhase μ f (-s)) E η -
      ((2 * Complex.I * ((-s : ℝ) : ℂ)) / b) * ψ (-s) * q‖ := by
  intro ψ
  have hR : shiftResolventCovariance μ (shiftSpectralPhase μ f s) E (-η) =
      conj (shiftResolventCovariance μ (shiftSpectralPhase μ f (-s)) E η) := by
    rw [shiftResolventCovariance_neg_height]
    simp_rw [conj_shiftSpectralPhase]
  have hM : conj (((2 * Complex.I * ((-s : ℝ) : ℂ)) / b) * ψ (-s) * q) =
      ((2 * Complex.I * (s : ℂ)) / conj b) * ψ s * conj q := by
    simp only [ψ, map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.ofReal_neg, map_neg,
      Complex.conj_ofReal, charFun_neg, Complex.conj_conj, neg_mul, mul_neg, neg_neg, neg_div, neg_div]
  rw [hR, ← hM, ← map_sub, Complex.norm_conj]

end LevyProbe
