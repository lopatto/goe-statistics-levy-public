module

public import Gaussian.GOEShiftVarianceWeight
public import CanonicalDefinitions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The normalized arcsine factor in the GOE variance. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

private theorem four_sub_sq_pos {x : ℝ} (hx : x ∈ Ioo (-2) 2) :
    0 < 4 - x^2 := by
  have h := (sq_lt_sq₀ (abs_nonneg x) (by norm_num : 0 ≤ (2 : ℝ))).mpr (abs_lt.mpr hx)
  rw [sq_abs] at h
  nlinarith only [h]

private theorem four_sub_sq_nonpos {x : ℝ} (hx : x ∉ Ioo (-2) 2) :
    4 - x^2 ≤ 0 := by
  have habs : 2 ≤ |x| := le_of_not_gt fun h => hx (abs_lt.mp h)
  have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) habs 2
  rw [sq_abs] at h
  nlinarith only [h]

theorem goeShiftVarianceEndpoint_zero_outside {x : ℝ} (hx : x ∉ Ioo (-2) 2) :
    goeShiftVarianceEndpoint x = 0 := by
  rw [goeShiftVarianceEndpoint, Real.sqrt_eq_zero_of_nonpos (four_sub_sq_nonpos hx), inv_zero]

private theorem hasDerivAt_arcsin_half {x : ℝ} (hx : x ∈ Ioo (-2) 2) :
    HasDerivAt (fun u : ℝ => Real.arcsin (u/2)) (goeShiftVarianceEndpoint x) x := by
  have hx₁ : -1 < x/2 := by linarith only [hx.1]
  have hx₂ : x/2 < 1 := by linarith only [hx.2]
  have h₂ : HasDerivAt (fun u : ℝ => u/2) (1/2) x :=
    (hasDerivAt_id x).div_const 2
  have h := (Real.hasDerivAt_arcsin hx₁.ne' hx₂.ne).comp x h₂
  have hS : Real.sqrt (4-x^2) = 2 * Real.sqrt (1-(x/2)^2) := by
    rw [show 4-x^2 = 4 * (1-(x/2)^2) by ring, Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
    have hfour : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hfour]
  refine h.congr_deriv ?_
  change (1 / Real.sqrt (1 - (x/2)^2)) * (1/2) = goeShiftVarianceEndpoint x
  rw [goeShiftVarianceEndpoint, hS]
  field_simp

/-- The total mass of the unnormalized arcsine endpoint factor. -/
theorem integral_goeShiftVarianceEndpoint_eq_pi :
    (∫ x, goeShiftVarianceEndpoint x) = Real.pi := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hx => goeShiftVarianceEndpoint_zero_outside hx)]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (-2 : ℝ) ≤ 2 by norm_num)
    (Real.continuous_arcsin.comp (continuous_id.div_const (2 : ℝ))).continuousOn
    (fun x hx => hasDerivAt_arcsin_half hx)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
      integrableOn_goeShiftVarianceEndpoint)
  rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
    integral_Ioc_eq_integral_Ioo] at hFTC
  rw [hFTC]
  norm_num [Real.arcsin_one, Real.arcsin_neg_one]

/-- The arcsine probability density on the semicircle support. -/
def goeArcsineDensity (x : ℝ) : ℝ :=
  Real.pi⁻¹ * goeShiftVarianceEndpoint x

theorem goeArcsineDensity_nonneg (x : ℝ) : 0 ≤ goeArcsineDensity x :=
  mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (goeShiftVarianceEndpoint_nonneg x)

theorem measurable_goeArcsineDensity : Measurable goeArcsineDensity :=
  measurable_goeShiftVarianceEndpoint.const_mul _

theorem integral_goeArcsineDensity_eq_one : (∫ x, goeArcsineDensity x) = 1 := by
  unfold goeArcsineDensity
  rw [integral_const_mul, integral_goeShiftVarianceEndpoint_eq_pi,
    inv_mul_cancel₀ Real.pi_pos.ne']

theorem integrable_goeArcsineDensity : Integrable goeArcsineDensity :=
  Integrable.of_integral_ne_zero (by rw [integral_goeArcsineDensity_eq_one]; exact one_ne_zero)

theorem even_goeArcsineDensity : Function.Even goeArcsineDensity := by
  intro x
  simp only [goeArcsineDensity, goeShiftVarianceEndpoint, neg_sq]

theorem integral_mul_goeArcsineDensity_eq_zero : (∫ x, x * goeArcsineDensity x) = 0 := by
  have h : (∫ x, x * goeArcsineDensity x) = -(∫ x, x * goeArcsineDensity x) := by
    calc
      _ = ∫ x : ℝ, (-x) * goeArcsineDensity (-x) :=
        (integral_neg_eq_self (fun x : ℝ => x * goeArcsineDensity x) volume).symm
      _ = _ := by
        have hOdd (x : ℝ) : (-x) * goeArcsineDensity (-x) = -(x * goeArcsineDensity x) := by
          rw [even_goeArcsineDensity x, neg_mul]
        simp_rw [hOdd, integral_neg]
  linarith only [h]

theorem integrable_mul_goeArcsineDensity : Integrable (fun x => x * goeArcsineDensity x) := by
  refine (integrable_goeArcsineDensity.const_mul 2).mono'
    (measurable_id.mul measurable_goeArcsineDensity).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ Ioo (-2) 2
  · rw [norm_mul, Real.norm_eq_abs x, Real.norm_of_nonneg (goeArcsineDensity_nonneg x)]
    exact mul_le_mul_of_nonneg_right (abs_lt.mpr hx).le
      (goeArcsineDensity_nonneg x)
  · simp [goeArcsineDensity, goeShiftVarianceEndpoint_zero_outside hx]

/-- The semicircle density is the squared radius defect times the arcsine
density, including at and outside the two endpoints. -/
theorem semicircleDensity_eq_goeArcsineDensity (x : ℝ) :
    semicircleDensity x = ((4-x^2)/2) * goeArcsineDensity x := by
  by_cases hx : x ∈ Ioo (-2) 2
  · have h := four_sub_sq_pos hx
    rw [semicircleDensity, max_eq_left h.le, goeArcsineDensity, goeShiftVarianceEndpoint]
    have hs : 0 < Real.sqrt (4-x^2) := Real.sqrt_pos.2 h
    have hs₂ := Real.sq_sqrt h.le
    field_simp [hs.ne', Real.pi_pos.ne']
    nlinarith only [hs₂]
  · have h := four_sub_sq_nonpos hx
    simp [semicircleDensity, max_eq_right h, goeArcsineDensity, goeShiftVarianceEndpoint_zero_outside hx]

end LevyProbe
