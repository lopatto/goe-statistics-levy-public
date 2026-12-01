module

public import Gaussian.CauchyWeightedSmoothing

/-! Pointwise comparison of the Cauchy convolution semigroup at different scales. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped FourierTransform NNReal

namespace LevyProbe

/-- `universalityperturbation2`: averaging a positive-scale Cauchy density
against another Cauchy law adds their scales pointwise. -/
theorem integral_cauchyPDFReal_sub_cauchyMeasure {a : ℝ≥0} (ha : 0 < a)
    (b : ℝ≥0) (x : ℝ) :
    (∫ y, cauchyPDFReal 0 a (x-y) ∂(cauchyMeasure 0 b)) = cauchyPDFReal 0 (a+b) x := by
  have h := cauchyWeightedDensity_eq_fourier (μ := cauchyMeasure 0 b)
    (position := id) (weight := fun _ => 1) measurable_id measurable_const
    (fun _ => by norm_num) ha x
  have hF : (fun ξ : ℝ => weightedCharacteristicTransform (cauchyMeasure 0 b) id (fun _ => 1)
      (2 * Real.pi * ξ) * (Real.exp (-(2 * Real.pi * (a : ℝ)) * |ξ|) : ℂ)) =
      (fun ξ : ℝ => (Real.exp (-(2 * Real.pi * ((a+b : ℝ≥0) : ℝ)) * |ξ|) : ℂ)) := by
    funext ξ
    have hChar (t : ℝ) :
        weightedCharacteristicTransform (cauchyMeasure 0 b) id (fun _ => 1) t =
          charFun (cauchyMeasure 0 b) t := by
      rw [weightedCharacteristicTransform, charFun_apply_real]
      simp only [Complex.ofReal_one, one_mul, id_eq]
    rw [hChar, charFun_cauchyMeasure_zero, Complex.ofReal_exp, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    push_cast
    ring
  rw [hF, fourier_exp_neg_abs_eq_cauchyPDFReal (by positivity : 0 < a+b)] at h
  simpa only [cauchyWeightedDensity, one_mul, id_eq, Complex.ofReal_re] using h

/-- `universalityperturbation2`: increasing the scale of a centered Cauchy
density increases it pointwise by at most the ratio of the scales. -/
theorem cauchyPDFReal_zero_le_scale_ratio {a b : ℝ≥0} (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    cauchyPDFReal 0 b x ≤ ((b : ℝ) / (a : ℝ)) * cauchyPDFReal 0 a x := by
  have ha' : 0 < (a : ℝ) := ha
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  rw [cauchyPDFReal_def, cauchyPDFReal_def, sub_zero]
  calc
    _ ≤ Real.pi⁻¹ * (b : ℝ) * (x^2 + (a : ℝ)^2)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact inv_anti₀ (by positivity)
        (add_le_add le_rfl (pow_le_pow_left₀ ha'.le hab' 2))
    _ = _ := by field_simp [ha'.ne']

end LevyProbe
