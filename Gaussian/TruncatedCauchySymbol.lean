module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The Fourier symbol of the one-dimensional symmetric cutoff Cauchy generator. -/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace LevyProbe

/-- `universalityperturbation2`: the nonnegative Fourier exponent of the
diffusive-sign kernel in LSY v4 (3.88). Writing the jump integrand via
`sinc` gives its continuous extension through the zero jump. -/
def truncatedCauchySymbol (density cutoff frequency : ℝ) : ℝ :=
  density * frequency ^ 2 *
    ∫ z in 0..cutoff, (Real.sinc (frequency * z / 2))^2

private theorem continuous_truncatedCauchyIntegrand (frequency : ℝ) :
    Continuous (fun z : ℝ => (Real.sinc (frequency * z / 2))^2) :=
  (Real.continuous_sinc.comp (by fun_prop)).pow 2

theorem truncatedCauchySymbol_integral {density cutoff : ℝ} (hCutoff : 0 ≤ cutoff) (frequency : ℝ) :
    truncatedCauchySymbol density cutoff frequency =
      2 * density * ∫ z in 0..cutoff, (1 - Real.cos (frequency * z)) / z^2 := by
  unfold truncatedCauchySymbol
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le hCutoff
  intro z hz
  dsimp only
  rcases eq_or_ne frequency 0 with rfl | hFrequency
  · simp
  · have hArg : frequency * z / 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero hFrequency hz.1.ne') (by norm_num)
    have hCos : 1 - Real.cos (frequency * z) = 2 * (Real.sin (frequency * z / 2)) ^ 2 := by
      have hSin := Real.sin_sq_eq_half_sub (frequency * z / 2)
      rw [show 2 * (frequency * z / 2) = frequency * z by ring] at hSin
      linarith only [hSin]
    rw [Real.sinc_of_ne_zero hArg, hCos]
    field_simp [hFrequency, hz.1.ne']

theorem continuous_truncatedCauchySymbol (density : ℝ) {cutoff : ℝ} (hCutoff : 0 ≤ cutoff) :
    Continuous (truncatedCauchySymbol density cutoff) := by
  have hBoth : Continuous (fun p : ℝ × ℝ => (Real.sinc (p.1 * p.2 / 2))^2) :=
    (Real.continuous_sinc.comp (by fun_prop)).pow 2
  have hIntegral : Continuous
      (fun frequency : ℝ => ∫ z in 0..cutoff, (Real.sinc (frequency * z / 2))^2) := by
    simpa only [intervalIntegral.integral_of_le hCutoff, ← integral_Icc_eq_integral_Ioc] using
      (continuous_parametric_integral_of_continuous
        (μ := volume) (f := fun frequency z => (Real.sinc (frequency * z / 2))^2)
        hBoth (isCompact_Icc (a := 0) (b := cutoff)))
  exact (continuous_const.mul (continuous_id.pow 2)).mul hIntegral

theorem truncatedCauchySymbol_nonneg {density cutoff : ℝ}
    (hDensity : 0 ≤ density) (hCutoff : 0 ≤ cutoff) (frequency : ℝ) :
    0 ≤ truncatedCauchySymbol density cutoff frequency :=
  mul_nonneg (mul_nonneg hDensity (sq_nonneg _))
    (intervalIntegral.integral_nonneg_of_forall hCutoff fun _ => sq_nonneg _)

theorem truncatedCauchySymbol_neg (density cutoff frequency : ℝ) :
    truncatedCauchySymbol density cutoff (-frequency) = truncatedCauchySymbol density cutoff frequency := by
  simp only [truncatedCauchySymbol, neg_sq, neg_mul, neg_div, Real.sinc_neg]

theorem truncatedCauchySymbol_mono_cutoff {density : ℝ} (hDensity : 0 ≤ density)
    {a b : ℝ} (hab : a ≤ b) (frequency : ℝ) :
    truncatedCauchySymbol density a frequency ≤ truncatedCauchySymbol density b frequency := by
  unfold truncatedCauchySymbol
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hDensity (sq_nonneg _))
  have hContinuous := continuous_truncatedCauchyIntegrand frequency
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hContinuous.intervalIntegrable 0 a) (hContinuous.intervalIntegrable a b)]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg_of_forall hab fun _ => sq_nonneg _)

theorem truncatedCauchySymbol_le {density cutoff : ℝ}
    (hDensity : 0 ≤ density) (hCutoff : 0 ≤ cutoff) (frequency : ℝ) :
    truncatedCauchySymbol density cutoff frequency ≤ density * frequency ^ 2 * cutoff := by
  unfold truncatedCauchySymbol
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hDensity (sq_nonneg _))
  have h := intervalIntegral.integral_mono_on (μ := volume) hCutoff
    ((continuous_truncatedCauchyIntegrand frequency).intervalIntegrable 0 cutoff)
    (continuous_const.intervalIntegrable 0 cutoff)
    (f := fun z => (Real.sinc (frequency * z / 2)) ^ 2) (g := fun _ => (1 : ℝ))
    (fun z _ => by
      rw [← sq_abs]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one _) 2)
  simpa using h

theorem truncatedCauchySymbol_lower_small {density cutoff frequency : ℝ}
    (hDensity : 0 ≤ density) (hCutoff : 0 ≤ cutoff) (hFrequency : cutoff * |frequency| ≤ 1) :
    density * frequency ^ 2 * cutoff / 4 ≤ truncatedCauchySymbol density cutoff frequency := by
  unfold truncatedCauchySymbol
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hDensity (sq_nonneg _))
  have h := intervalIntegral.integral_mono_on (μ := volume) hCutoff
    (continuous_const.intervalIntegrable 0 cutoff)
    ((continuous_truncatedCauchyIntegrand frequency).intervalIntegrable 0 cutoff)
    (f := fun _ => (1 / 4 : ℝ)) (g := fun z => (Real.sinc (frequency * z / 2)) ^ 2)
    (fun z hz => by
      have hArg : |frequency * z / 2| ≤ 1 / 2 := by
        rw [abs_div, abs_mul, abs_of_nonneg hz.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h := mul_le_mul_of_nonneg_left hz.2 (abs_nonneg frequency)
        linarith only [h, hFrequency, mul_comm cutoff |frequency|]
      have hπ : |frequency * z / 2| < Real.pi / 2 :=
        hArg.trans_lt (by linarith [Real.two_le_pi])
      have hCos := Real.one_sub_sq_div_two_le_cos (x := frequency * z / 2)
      have hSquare : (frequency * z / 2)^2 ≤ (1 / 2 : ℝ)^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hArg 2
      have hSinc : 1 / 2 ≤ Real.sinc (frequency * z / 2) := by
        linarith only [hCos, hSquare, Real.cos_le_sinc hπ]
      have hPow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hSinc 2
      norm_num at hPow ⊢
      exact hPow)
  simpa [div_eq_mul_inv, mul_comm] using h

/-- `universalityperturbation2`: at frequencies above the reciprocal cutoff,
the damping exponent grows at least linearly. -/
theorem truncatedCauchySymbol_lower_large {density cutoff frequency : ℝ}
    (hDensity : 0 ≤ density) (hFrequency : 1 ≤ cutoff * |frequency|) :
    density * |frequency| / 4 ≤ truncatedCauchySymbol density cutoff frequency := by
  have hAbs : 0 < |frequency| := by
    rcases (abs_nonneg frequency).eq_or_lt with h | h
    · rw [← h, mul_zero] at hFrequency
      norm_num at hFrequency
    · exact h
  have hScale : |frequency|⁻¹ ≤ cutoff := by
    apply (inv_le_iff_one_le_mul₀ hAbs).mpr
    simpa only [mul_comm] using hFrequency
  have hLow := truncatedCauchySymbol_lower_small
    (cutoff := |frequency|⁻¹) hDensity (inv_nonneg.mpr hAbs.le) (frequency := frequency)
    (by rw [inv_mul_cancel₀ hAbs.ne'])
  apply le_trans _ (truncatedCauchySymbol_mono_cutoff hDensity hScale frequency)
  rw [← sq_abs, pow_two, mul_assoc density, mul_assoc, mul_inv_cancel₀ hAbs.ne', mul_one] at hLow
  exact hLow

end LevyProbe
