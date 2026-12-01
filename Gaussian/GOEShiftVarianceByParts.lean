module

public import Gaussian.GOEShiftSemicircleDerivative
public import Gaussian.GOEShiftDividedDifference
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The scalar integration by parts in the BEYY GOE variance. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

theorem semicircleDensity_nonneg (x : ℝ) : 0 ≤ semicircleDensity x := by
  unfold semicircleDensity
  positivity

theorem integrable_semicircleDensity : Integrable semicircleDensity := by
  refine (integrable_goeArcsineDensity.const_mul 2).mono'
    continuous_semicircleDensity.measurable.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (semicircleDensity_nonneg x), semicircleDensity_eq_goeArcsineDensity]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg x]) (goeArcsineDensity_nonneg x)

private theorem goeArcsineDensity_eq_zero_outside {x : ℝ} (hx : x ∉ Ioo (-2) 2) :
    goeArcsineDensity x = 0 := by
  simp only [goeArcsineDensity, goeShiftVarianceEndpoint_zero_outside hx, mul_zero]

/-- A fixed divided-difference integral is equal to its quadratic energy
form after one integration by parts against the semicircle density. -/
theorem twice_integral_semicircle_mul_deriv_dividedDifference
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {C : ℝ}
    (hC : ∀ x, |deriv f x| ≤ C) (x : ℝ) :
    2 * (∫ y, semicircleDensity y * deriv f y * spectralDividedDifference f x y) =
      ∫ y, (semicircleDensity y + (y / 2) * goeArcsineDensity y * (y-x)) *
        spectralDividedDifference f x y ^ 2 := by
  let q (y : ℝ) := spectralDividedDifference f x y
  let U (y : ℝ) := spectralSquaredDifferenceOverGap f x y
  let F (y : ℝ) := semicircleDensity y * U y
  let T₁ (y : ℝ) := semicircleDensity y * deriv f y * q y
  let T₂ (y : ℝ) := semicircleDensity y * q y ^ 2
  let T₃ (y : ℝ) := (y / 2) * goeArcsineDensity y * (y-x) * q y ^ 2
  let D (y : ℝ) := 2*T₁ y - T₂ y - T₃ y
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hff : Continuous (deriv f) := hf.continuous_deriv_one
  have hq : Continuous q := continuous_spectralDividedDifference_right hf x
  have hb (y : ℝ) : |q y| ≤ C := abs_spectralDividedDifference_le hf hC x y
  have hT₁I : Integrable T₁ := by
    refine (integrable_semicircleDensity.mul_const (C^2)).mono'
      ((continuous_semicircleDensity.mul hff).mul hq).measurable.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    change ‖semicircleDensity y * deriv f y * q y‖ ≤ _
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (semicircleDensity_nonneg y),
      Real.norm_eq_abs (deriv f y), Real.norm_eq_abs (q y), mul_assoc, pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hC y) (hb y) (abs_nonneg _) hC₀)
      (semicircleDensity_nonneg y)
  have hT₂I : Integrable T₂ := by
    refine (integrable_semicircleDensity.mul_const (C^2)).mono'
      (continuous_semicircleDensity.mul (hq.pow 2)).measurable.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    change ‖semicircleDensity y * q y ^ 2‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (semicircleDensity_nonneg y), norm_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hb y) 2)
      (semicircleDensity_nonneg y)
  have hT₃I : Integrable T₃ := by
    have hM : Measurable T₃ := by
      unfold T₃
      have := hq.measurable
      have := measurable_goeArcsineDensity
      fun_prop
    refine (integrable_goeArcsineDensity.const_mul ((2+|x|)*C^2)).mono'
      hM.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ Ioo (-2) 2
    · have hyabs : |y| ≤ 2 := (abs_lt.mpr hy).le
      have hyhalf : |y/2| ≤ 1 := by
        rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
        linarith only [hyabs]
      have hgap : |y-x| ≤ 2+|x| := by
        have hg := abs_sub_le y 0 x
        simp only [sub_zero, zero_sub, abs_neg] at hg
        linarith only [hg,hyabs]
      change ‖(y / 2) * goeArcsineDensity y * (y-x) * q y ^ 2‖ ≤ _
      simp only [norm_mul, norm_pow, Real.norm_eq_abs (y/2),
        Real.norm_of_nonneg (goeArcsineDensity_nonneg y), Real.norm_eq_abs (y-x),
        Real.norm_eq_abs (q y)]
      calc
        _ ≤ (1 * goeArcsineDensity y * (2+|x|)) * C^2 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hyhalf (goeArcsineDensity_nonneg y))
            hgap (abs_nonneg _) (mul_nonneg zero_le_one (goeArcsineDensity_nonneg y)))
            (pow_le_pow_left₀ (abs_nonneg _) (hb y) 2) (sq_nonneg _)
            (mul_nonneg (mul_nonneg zero_le_one (goeArcsineDensity_nonneg y)) (by positivity))
        _ = _ := by ring
    · simp [T₃, goeArcsineDensity_eq_zero_outside hy]
  have hDInt₁ : Integrable (fun y => 2*T₁ y - T₂ y) := (hT₁I.const_mul (2 : ℝ)).sub hT₂I
  have hDInt : Integrable D := hDInt₁.sub hT₃I
  have hUc : Continuous U := continuous_iff_continuousAt.2 fun y =>
    (hasDerivAt_spectralSquaredDifferenceOverGap hf x y).continuousAt
  have hFc : Continuous F := continuous_semicircleDensity.mul hUc
  have hDiff (y : ℝ) (hy : y ∈ Ioo (-2) 2) : HasDerivAt F (D y) y := by
    refine ((hasDerivAt_semicircleDensity_of_mem_bulk hy).mul
      (hasDerivAt_spectralSquaredDifferenceOverGap hf x y)).congr_deriv ?_
    change (-(y/2)*goeArcsineDensity y) * U y +
      semicircleDensity y * (2 * deriv f y * q y - q y ^ 2) = _
    rw [show U y = (y-x)*q y^2 from
      spectralSquaredDifferenceOverGap_eq_gap_mul_dividedDifference_sq f x y]
    dsimp only [D,T₁,T₂,T₃]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (-2 : ℝ) ≤ 2 by norm_num) hFc.continuousOn hDiff hDInt.intervalIntegrable
  have hF₁ : F 2 = 0 := by norm_num [F, semicircleDensity]
  have hF₂ : F (-2) = 0 := by norm_num [F, semicircleDensity]
  have hD₀ (y : ℝ) (hy : y ∉ Ioo (-2) 2) : D y = 0 := by
    simp [D, T₁, T₂, T₃, semicircleDensity_eq_goeArcsineDensity,
      goeArcsineDensity_eq_zero_outside hy]
  rw [hF₁, hF₂, sub_zero, intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
    integral_Ioc_eq_integral_Ioo, setIntegral_eq_integral_of_forall_compl_eq_zero hD₀] at hFTC
  change (∫ y, 2*T₁ y - T₂ y - T₃ y) = 0 at hFTC
  rw [integral_sub hDInt₁ hT₃I, integral_sub (hT₁I.const_mul (2 : ℝ)) hT₂I,
    integral_const_mul] at hFTC
  change 2 * (∫ y, T₁ y) = ∫ y,
    (semicircleDensity y + (y / 2) * goeArcsineDensity y * (y-x)) * q y^2
  simp_rw [add_mul]
  change 2 * (∫ y, T₁ y) = ∫ y, T₂ y + T₃ y
  rw [integral_add hT₂I hT₃I]
  linarith only [hFTC]

end LevyProbe
