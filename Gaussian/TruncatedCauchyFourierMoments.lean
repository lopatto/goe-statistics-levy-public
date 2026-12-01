module

public import Gaussian.TruncatedCauchySymbol
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Frequency integrability and all polynomial moments for the cutoff Cauchy transform. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Nat

namespace LevyProbe

private theorem integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a * |x|)) := by
  have hPositive : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -a) (neg_neg_of_pos ha) 0).congr_fun
      (fun x hx => by rw [abs_of_nonneg (mem_Ioi.mp hx).le]) measurableSet_Ioi
  have hNegative : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic ha 0).congr_fun
      (fun x hx => by rw [abs_of_nonpos (mem_Iic.mp hx), neg_mul_neg]) measurableSet_Iic
  have hUnion : Ioi (0 : ℝ) ∪ Iic 0 = univ := by
    ext x
    simpa only [mem_union, mem_Ioi, mem_Iic, mem_univ, iff_true] using lt_or_ge 0 x
  have h := hPositive.union hNegative
  rwa [hUnion, integrableOn_univ] at h

/-- `universalityperturbation2`: the cutoff changes the global linear
lower bound of the exponent by at most one reciprocal-cutoff term. -/
theorem truncatedCauchySymbol_lower_linear {density cutoff : ℝ} (hDensity : 0 ≤ density)
    (hCutoff : 0 < cutoff) (frequency : ℝ) :
    density * |frequency| / 4 - density / (4 * cutoff) ≤
      truncatedCauchySymbol density cutoff frequency := by
  by_cases hFrequency : 1 ≤ cutoff * |frequency|
  · exact (sub_le_self _ (by positivity)).trans (truncatedCauchySymbol_lower_large hDensity hFrequency)
  · have hSmall : |frequency| ≤ cutoff⁻¹ := by
      have h : |frequency| ≤ 1 / cutoff :=
        (le_div_iff₀ hCutoff).mpr (by linarith only [not_le.mp hFrequency, mul_comm cutoff |frequency|])
      simpa only [one_div] using h
    have hMultiply := mul_le_mul_of_nonneg_left hSmall (show 0 ≤ density / 4 by positivity)
    have hLower : density * |frequency| / 4 - density / (4 * cutoff) ≤ 0 := by
      rw [show density / (4 * cutoff) = density / 4 * cutoff⁻¹ by ring]
      linarith only [hMultiply]
    exact hLower.trans (truncatedCauchySymbol_nonneg hDensity hCutoff.le frequency)

/-- `universalityperturbation2`: the characteristic transform has every
spatial moment used by Fourier differentiation of the heat kernel. -/
theorem integrable_abs_pow_mul_truncatedCauchyExp {time density cutoff : ℝ}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (k : ℕ) :
    Integrable (fun frequency : ℝ =>
      |frequency| ^ k * Real.exp (-time * truncatedCauchySymbol density cutoff frequency)) := by
  let a := time * density / 8
  let H := Real.exp (time * density / (4 * cutoff))
  let M := (k ! : ℝ) / a ^ k
  have ha : 0 < a := by dsimp [a]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hH : 0 ≤ H := Real.exp_nonneg _
  have hDom := (integrable_exp_neg_mul_abs ha).const_mul (M * H)
  have hSymbolCont := continuous_truncatedCauchySymbol density hCutoff.le
  apply hDom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
  filter_upwards with frequency
  have hExp : Real.exp (-time * truncatedCauchySymbol density cutoff frequency) ≤
      H * Real.exp (-(2 * a) * |frequency|) := by
    unfold H
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hLower := truncatedCauchySymbol_lower_linear hDensity.le hCutoff frequency
    have hMul := mul_le_mul_of_nonneg_left hLower hTime.le
    unfold a
    rw [show time * density / (4 * cutoff) = time * (density / (4 * cutoff)) by ring]
    nlinarith only [hMul]
  have hPower : |frequency| ^ k ≤ M * Real.exp (a * |frequency|) := by
    have h := Real.pow_div_factorial_le_exp (a * |frequency|) (mul_nonneg ha.le (abs_nonneg frequency)) k
    have hFactorial : 0 < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hScaled := (div_le_iff₀ hFactorial).mp h
    rw [mul_pow] at hScaled
    unfold M
    have hScaled' : |frequency| ^ k * a ^ k ≤ Real.exp (a * |frequency|) * (k ! : ℝ) := by
      rw [mul_comm (|frequency| ^ k)]
      exact hScaled
    exact ((le_div_iff₀ (pow_pos ha k)).mpr hScaled').trans_eq (by ring)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_nonneg _))]
  calc
    _ ≤ (M * Real.exp (a * |frequency|)) * (H * Real.exp (-(2 * a) * |frequency|)) :=
      mul_le_mul hPower hExp (Real.exp_nonneg _) (mul_nonneg hM (Real.exp_nonneg _))
    _ = _ := by
      rw [show ∀ e₁ e₂ : ℝ, (M * e₁) * (H * e₂) = (M * H) * (e₁ * e₂) by intros; ring,
        ← Real.exp_add, show a * |frequency| + -(2 * a) * |frequency| = -a * |frequency| by ring]

end LevyProbe
