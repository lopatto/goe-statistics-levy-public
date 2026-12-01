module

public import Gaussian.GOEShiftArcsineStieltjes
public import Gaussian.GOECDFResolventTransfer
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The semicircle derivative and the arcsine resolvent relation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

theorem continuous_semicircleDensity : Continuous semicircleDensity := by
  unfold semicircleDensity
  fun_prop

private theorem four_sub_sq_pos_in_bulk {x : ℝ} (hx : x ∈ Ioo (-2) 2) :
    0 < 4 - x^2 := by
  nlinarith only [mul_pos (sub_pos.mpr hx.2) (show 0 < x+2 by linarith only [hx.1])]

/-- Inside the spectral support, the derivative of the semicircle density
is minus half the position times the arcsine density. -/
theorem hasDerivAt_semicircleDensity_of_mem_bulk {x : ℝ} (hx : x ∈ Ioo (-2) 2) :
    HasDerivAt semicircleDensity (-(x / 2) * goeArcsineDensity x) x := by
  have hPoly : HasDerivAt (fun t : ℝ => 4-t^2) (-(2*x)) x := by
    simpa using HasDerivAt.fun_sub (hasDerivAt_const x (4 : ℝ)) ((hasDerivAt_id x).pow 2)
  have hq := four_sub_sq_pos_in_bulk hx
  have h := ((Real.hasDerivAt_sqrt hq.ne').comp x hPoly).div_const (2 * Real.pi)
  have hDeriv :
      HasDerivAt (fun t : ℝ => Real.sqrt (4-t^2) / (2 * Real.pi))
        (-(x / 2) * goeArcsineDensity x) x := by
    refine h.congr_deriv ?_
    change (1 / (2 * Real.sqrt (4-x^2))) * (-(2*x)) / (2 * Real.pi) = _
    rw [goeArcsineDensity, goeShiftVarianceEndpoint]
    field_simp [Real.pi_pos.ne', (Real.sqrt_pos.2 hq).ne']
  have heq : semicircleDensity =ᶠ[𝓝 x] (fun t => Real.sqrt (4-t^2) / (2*Real.pi)) := by
    have hmem : ∀ᶠ t in 𝓝 x, t ∈ Ioo (-2) 2 := isOpen_Ioo.mem_nhds hx
    filter_upwards [hmem] with t ht
    simp only [semicircleDensity, max_eq_left (four_sub_sq_pos_in_bulk ht).le]
  exact hDeriv.congr_of_eventuallyEq heq

private theorem goeArcsineDensity_zero_outside {x : ℝ} (hx : x ∉ Ioo (-2) 2) :
    goeArcsineDensity x = 0 := by
  simp only [goeArcsineDensity, goeShiftVarianceEndpoint_zero_outside hx, mul_zero]

theorem integrable_goeArcsineDensity_mul_scalarResolvent_sq (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Integrable (fun x => Complex.ofReal (goeArcsineDensity x) * helfferScalarResolvent x E η ^ 2) := by
  have hR : Measurable (fun x : ℝ => helfferScalarResolvent x E η) := by
    unfold helfferScalarResolvent
    fun_prop
  have hA : Measurable (fun x => Complex.ofReal (goeArcsineDensity x)) :=
    Complex.continuous_ofReal.measurable.comp measurable_goeArcsineDensity
  refine (integrable_goeArcsineDensity.mul_const ((|η|⁻¹)^2)).mono'
    (hA.mul (hR.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (goeArcsineDensity_nonneg x), norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_helfferScalarResolvent_le_inv_height x E hη) 2)
    (goeArcsineDensity_nonneg x)

/-- Integration by parts against the semicircle density gives the exact
differential identity for the arcsine transform. -/
theorem goeArcsineStieltjes_pole_sq_relation (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
    z * goeArcsineStieltjes E η + (z^2-4) *
      (∫ x, Complex.ofReal (goeArcsineDensity x) * helfferScalarResolvent x E η ^ 2) = 0 := by
  intro z
  let R (x : ℝ) := helfferScalarResolvent x E η
  let A (x : ℝ) := Complex.ofReal (goeArcsineDensity x)
  let F (x : ℝ) := Complex.ofReal (semicircleDensity x) * R x
  let D (x : ℝ) := (2 : ℂ)⁻¹ * (z * (A x * R x) + (z^2-4) * (A x * R x^2))
  have hARI : Integrable (fun x => A x * R x) :=
    integrable_goeArcsineDensity_mul_scalarResolvent E hη
  have hASqI : Integrable (fun x => A x * R x^2) :=
    integrable_goeArcsineDensity_mul_scalarResolvent_sq E hη
  have hSumI : Integrable (fun x => z * (A x * R x) + (z^2-4) * (A x * R x^2)) :=
    (hARI.const_mul z).add (hASqI.const_mul _)
  have hDI : Integrable D := hSumI.const_mul (2 : ℂ)⁻¹
  have hRc : Continuous R := continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_helfferScalarResolvent_spectral x E hη).continuousAt
  have hFc : Continuous F := (Complex.continuous_ofReal.comp continuous_semicircleDensity).mul hRc
  have hD (x : ℝ) (hx : x ∈ Ioo (-2) 2) : HasDerivAt F (D x) x := by
    have hρ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_semicircleDensity_of_mem_bulk hx)
    refine (hρ.fun_mul (hasDerivAt_helfferScalarResolvent_spectral x E hη)).congr_deriv ?_
    change Complex.ofReal (-(x/2) * goeArcsineDensity x) * R x +
      Complex.ofReal (semicircleDensity x) * (-(R x)^2) = D x
    have hPole : R x = ((x : ℂ)-z)⁻¹ := by simp only [R, helfferScalarResolvent, z, sub_add_eq_sub_sub]
    have hDen : (x : ℂ)-z ≠ 0 := by
      intro he
      have hIm := congrArg Complex.im he
      simp [z, Complex.mul_im, hη] at hIm
    rw [semicircleDensity_eq_goeArcsineDensity]
    dsimp only [D,A]
    rw [hPole]
    push_cast
    field_simp [hDen]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (-2 : ℝ) ≤ 2 by norm_num) hFc.continuousOn hD hDI.intervalIntegrable
  have hF₁ : F 2 = 0 := by norm_num [F, semicircleDensity]
  have hF₂ : F (-2) = 0 := by norm_num [F, semicircleDensity]
  have hOutside (x : ℝ) (hx : x ∉ Ioo (-2) 2) : D x = 0 := by
    simp [D, A, goeArcsineDensity_zero_outside hx]
  rw [hF₁, hF₂, sub_zero, intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
    integral_Ioc_eq_integral_Ioo, setIntegral_eq_integral_of_forall_compl_eq_zero hOutside] at hFTC
  change (∫ x, (2 : ℂ)⁻¹ * (z * (A x * R x) + (z^2-4) * (A x * R x^2))) = 0 at hFTC
  rw [integral_const_mul, integral_add (hARI.const_mul z) (hASqI.const_mul _),
    integral_const_mul, integral_const_mul] at hFTC
  have h := (mul_eq_zero.mp hFTC).resolve_left (inv_ne_zero (by norm_num))
  exact h

end LevyProbe
