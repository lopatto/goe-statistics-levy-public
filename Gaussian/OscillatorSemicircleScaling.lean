module

public import Gaussian.HermiteSemicircleMean
public import CanonicalDefinitions
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Converting count masses from the oscillator coordinates to the normalized GOE. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

private theorem sqrt_max_zero_eq (x : ℝ) : Real.sqrt (max x 0) = Real.sqrt x := by
  rcases le_total 0 x with h|h
  · rw [max_eq_left h]
  · rw [max_eq_right h,Real.sqrt_eq_zero_of_nonpos h,Real.sqrt_zero]

/-- The oscillator density has the exact Jacobian and particle factor
for the manuscript's normalized semicircle. -/
theorem oscillatorSemicircleDensity_at_normalized_energy {n : ℕ} (hn : 0 < n) (E : ℝ) :
    let a := Real.sqrt ((n : ℝ)/2)
    oscillatorSemicircleDensity n (a*E) = ((n : ℝ)/a)*semicircleDensity E := by
  intro a
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha : 0 < a := Real.sqrt_pos.2 (half_pos hN)
  have hSq : a^2=(n : ℝ)/2 := Real.sq_sqrt (div_nonneg hN.le (by norm_num : 0 ≤ (2 : ℝ)))
  have hGap : 2*(n : ℝ)-(a*E)^2 = a^2*(4-E^2) := by
    rw [mul_pow]
    nlinarith only [hSq]
  unfold oscillatorSemicircleDensity semicircleDensity
  rw [hGap,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le,sqrt_max_zero_eq]
  have he : (n : ℝ) = 2*a^2 := by linarith only [hSq]
  field_simp [ha.ne',Real.pi_pos.ne']
  rw [he]
  ring

/-- The hard half-line count in oscillator coordinates matches the
normalized semicircle CDF multiplied by the dimension. -/
theorem integral_Iio_oscillatorSemicircleDensity_scale {n : ℕ} (hn : 0 < n) (E : ℝ) :
    let a := Real.sqrt ((n : ℝ)/2)
    (∫ x in Iio (a*E), oscillatorSemicircleDensity n x) =
      (n : ℝ)*(∫ x in Iio E, semicircleDensity x) := by
  intro a
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha : 0 < a := Real.sqrt_pos.2 (half_pos hN)
  have hS (x : ℝ) : semicircleDensity (-x) = semicircleDensity x := by
    simp only [semicircleDensity,neg_sq]
  have hD : (∫ x in Iic (a*E), oscillatorSemicircleDensity n x) =
      ∫ x in Ioi (a*(-E)), oscillatorSemicircleDensity n x := by
    have h := integral_comp_neg_Iic (a*E) (oscillatorSemicircleDensity n)
    simp_rw [oscillatorSemicircleDensity_neg] at h
    simpa only [mul_neg,neg_mul] using h
  have hF : (∫ x in Iic E, semicircleDensity x) = ∫ x in Ioi (-E), semicircleDensity x := by
    have h := integral_comp_neg_Iic E semicircleDensity
    simpa only [hS] using h
  have hPoint (x : ℝ) : oscillatorSemicircleDensity n (a*x) =
      ((n : ℝ)/a)*semicircleDensity x := oscillatorSemicircleDensity_at_normalized_energy hn x
  have hMap := integral_comp_mul_left_Ioi (oscillatorSemicircleDensity n) (-E) ha
  simp_rw [hPoint] at hMap
  rw [integral_const_mul,smul_eq_mul] at hMap
  rw [← integral_Iic_eq_integral_Iio,← integral_Iic_eq_integral_Iio,hD,hF]
  calc
    _ = a*(a⁻¹*(∫ x in Ioi (a*(-E)), oscillatorSemicircleDensity n x)) := by
      rw [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
    _ = a*(((n : ℝ)/a)*(∫ x in Ioi (-E), semicircleDensity x)) :=
      congrArg (a*·) hMap.symm
    _ = _ := by field_simp [ha.ne']

/-- The comparison in normalized energies controls the expected count
around any real threshold, in the manuscript's exact semicircle scaling. -/
theorem eventually_abs_hermiteProjectionDiagonal_normalized_left_mass_sub_semicircle_le
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : ℝ,
      |(∫ x in Iio (Real.sqrt ((n : ℝ)/2)*E), hermiteProjectionDiagonal n x)-
        (n : ℝ)*(∫ x in Iio E, semicircleDensity x)| ≤ (n : ℝ)^ε := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_abs_hermiteProjectionDiagonal_left_mass_sub_oscillatorSemicircle_le hε]
    with n hn hMean
  intro E
  rw [← integral_Iio_oscillatorSemicircleDensity_scale (show 0 < n from hn) E]
  exact hMean _

end LevyProbe
