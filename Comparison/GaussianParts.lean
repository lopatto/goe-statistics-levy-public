module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integration by parts for a centered Gaussian

Differentiate the observable times the Gaussian density. Integrability of
both the product and its derivative gives a zero integral of the derivative
on the whole real line.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace LevyProbe

private theorem hasDerivAt_gaussianPDFReal_zero {v : NNReal} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v) (-(x/(v : ℝ)) * gaussianPDFReal 0 v x) x := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  let A := (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹
  let q (y : ℝ) := -(y^2)/(2*(v:ℝ))
  have hq : HasDerivAt q (-(x/(v:ℝ))) x := by
    have h := ((hasDerivAt_pow 2 x).neg).div_const (2*(v:ℝ))
    convert h using 1
    norm_num
    field_simp
  have h := hq.exp.const_mul A
  rw [gaussianPDFReal_def]
  convert h using 1
  · funext y
    simp [A,q]
  · simp [A,q]
    ring

private theorem integrable_gaussianPDFReal_mul {v : NNReal} (hv : v ≠ 0) {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 v)) : Integrable (fun x => gaussianPDFReal 0 v x * f x) := by
  rw [gaussianReal_of_var_ne_zero _ hv] at hf
  have h := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 v)
    (ae_of_all _ fun _ => gaussianPDF_lt_top)).1 hf
  simpa only [smul_eq_mul, gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)] using h

/-- `gawestimatef2`: one-dimensional Gaussian integration by parts for an
observable whose value, derivative and product with the coordinate are integrable. -/
theorem integral_mul_gaussianReal_eq_variance_mul_integral_derivative {v : NNReal} (hv : v ≠ 0)
    {f f' : ℝ → ℝ} (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hf : Integrable f (gaussianReal 0 v)) (hf' : Integrable f' (gaussianReal 0 v))
    (hxf : Integrable (fun x => x * f x) (gaussianReal 0 v)) :
    (∫ x, x * f x ∂(gaussianReal 0 v)) = (v : ℝ) * ∫ x, f' x ∂(gaussianReal 0 v) := by
  let φ := gaussianPDFReal 0 v
  let g (x : ℝ) := φ x * (x * f x)
  let g' (x : ℝ) := φ x * f' x
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hg : Integrable g := integrable_gaussianPDFReal_mul hv hxf
  have hg' : Integrable g' := integrable_gaussianPDFReal_mul hv hf'
  have hprod (x : ℝ) : HasDerivAt (fun y => φ y * f y) (g' x - (v : ℝ)⁻¹ * g x) x := by
    have h := (hasDerivAt_gaussianPDFReal_zero hv x).mul (hderiv x)
    convert h using 1
    change φ x * f' x - (v : ℝ)⁻¹ * (φ x * (x * f x)) =
      -(x/(v:ℝ)) * φ x * f x + φ x * f' x
    rw [div_eq_mul_inv]
    ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hprod
    (hg'.sub (hg.const_mul (v : ℝ)⁻¹)) (integrable_gaussianPDFReal_mul hv hf)
  rw [integral_sub hg' (hg.const_mul (v : ℝ)⁻¹), integral_const_mul] at hzero
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  change (∫ x, g x) = (v : ℝ) * ∫ x, g' x
  rw [sub_eq_zero.mp hzero]
  field_simp

/-- `gawestimatef2`: bounded smooth scalar tests satisfy the Gaussian identity
under the exact variance parameter used by `gaussianReal`. -/
theorem integral_mul_gaussianReal_eq_variance_mul_integral_of_bounded {v : NNReal} (hv : v ≠ 0)
    {f f' : ℝ → ℝ} (hderiv : ∀ x, HasDerivAt f (f' x) x) {C C' : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) (hC' : ∀ x, ‖f' x‖ ≤ C') :
    (∫ x, x * f x ∂(gaussianReal 0 v)) = (v : ℝ) * ∫ x, f' x ∂(gaussianReal 0 v) := by
  let μ := gaussianReal 0 v
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (hderiv x).continuousAt
  have hf' : Measurable f' := by
    have heq : f' = deriv f := funext fun x => (hderiv x).deriv.symm
    rw [heq]
    exact measurable_deriv f
  have hx : Integrable (id : ℝ → ℝ) μ := memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  refine integral_mul_gaussianReal_eq_variance_mul_integral_derivative hv hderiv
    ((integrable_const C).mono' hf.measurable.aestronglyMeasurable (ae_of_all μ hC))
    ((integrable_const C').mono' hf'.aestronglyMeasurable (ae_of_all μ hC')) ?_
  refine (hx.norm.mul_const C).mono' (measurable_id.mul hf.measurable).aestronglyMeasurable
    (ae_of_all μ fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

end LevyProbe
