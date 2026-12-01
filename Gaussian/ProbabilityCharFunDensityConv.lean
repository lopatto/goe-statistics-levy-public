module

public import Gaussian.ProbabilityCharFunDensity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Pointwise densities under convolution of probability laws. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped FourierTransform

namespace LevyProbe

/-- `universalityperturbation2`: convolution with a probability measure
averages translates of a probability density with integrable characteristic
transform. The identity holds pointwise by Fourier inversion and Fubini. -/
theorem probabilityCharFunDensity_conv {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (charFun μ)) (x : ℝ) :
    probabilityCharFunDensity (ν ∗ μ) x = ∫ y, probabilityCharFunDensity μ (x - y) ∂ν := by
  let φ (ξ : ℝ) := charFun μ (2 * Real.pi * ξ)
  let F (ξ y : ℝ) : ℂ := Complex.exp (↑(-2 * Real.pi * ξ * (x - y)) * Complex.I) * φ ξ
  have hφ : Integrable φ := hμ.comp_mul_left' (by positivity : 2 * Real.pi ≠ 0)
  have hφCont : Continuous φ := continuous_charFun.comp (by fun_prop)
  have hProd : Integrable (Function.uncurry F) ((volume : Measure ℝ).prod ν) := by
    refine (hφ.norm.mul_prod (integrable_const (1 : ℝ) (μ := ν))).mono'
      (by dsimp [F, Function.uncurry]; fun_prop) ?_
    filter_upwards with p
    change ‖Complex.exp (↑(-2 * Real.pi * p.1 * (x - p.2)) * Complex.I) * φ p.1‖ ≤ ‖φ p.1‖ * 1
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_one]
  have hFourier : 𝓕 (fun ξ : ℝ => charFun (ν ∗ μ) (2 * Real.pi * ξ)) x =
      ∫ y : ℝ, (∫ ξ, F ξ y) ∂ν := by
    calc
      _ = ∫ ξ, ∫ y, F ξ y ∂ν := by
        rw [Real.fourier_real_eq_integral_exp_smul]
        apply integral_congr_ae
        filter_upwards with ξ
        rw [smul_eq_mul, charFun_conv, charFun_apply_real (μ := ν)]
        rw [← integral_mul_const, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        dsimp [F, φ]
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      _ = _ := integral_integral_swap hProd
  change (𝓕 (fun ξ : ℝ => charFun (ν ∗ μ) (2 * Real.pi * ξ)) x).re = _
  have hOuter : Integrable (fun y => ∫ ξ, F ξ y) ν := hProd.integral_prod_right
  rw [hFourier, ← RCLike.re_to_complex, ← integral_re hOuter]
  apply integral_congr_ae
  filter_upwards with y
  rw [RCLike.re_to_complex]
  unfold probabilityCharFunDensity
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [F, φ, smul_eq_mul]

end LevyProbe
