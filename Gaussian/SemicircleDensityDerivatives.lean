module

public import Gaussian.NativeQuantileCumulatives
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds

/-! Exact first and second spatial derivatives of the input semicircle density. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

private theorem four_sub_sq_pos_of_abs_lt_two {x : ℝ} (hx : |x| < 2) : 0 < 4-x^2 := by
  rw [abs_lt] at hx
  nlinarith only [mul_pos (sub_pos.mpr hx.2) (by linarith only [hx.1] : 0 < 2+x)]

private theorem hasDerivAt_semicircleRadical {x : ℝ} (hx : |x| < 2) :
    HasDerivAt (fun e : ℝ => Real.sqrt (4-e^2)) (-x/Real.sqrt (4-x^2)) x := by
  have hR := four_sub_sq_pos_of_abs_lt_two hx
  have hPol : HasDerivAt (fun e : ℝ => 4-e^2) (-2*x) x := by
    convert (((hasDerivAt_id x).pow 2).const_sub (4 : ℝ)) using 1 <;> simp
  have h := (Real.hasDerivAt_sqrt hR.ne').comp x hPol
  convert h using 1
  · rfl
  field_simp [(Real.sqrt_pos.mpr hR).ne']

theorem hasDerivAt_semicircleDensity_native {x : ℝ} (hx : |x| < 2) :
    HasDerivAt semicircleDensity (-x/((2*Real.pi)*Real.sqrt (4-x^2))) x := by
  have hR := four_sub_sq_pos_of_abs_lt_two hx
  have h := (hasDerivAt_semicircleRadical hx).div_const (2*Real.pi)
  have he : (-x/Real.sqrt (4-x^2))/(2*Real.pi) =
      -x/((2*Real.pi)*Real.sqrt (4-x^2)) := by ring
  rw [he] at h
  apply h.congr_of_eventuallyEq
  have hNear : ∀ᶠ y : ℝ in 𝓝 x, |y| < 2 :=
    continuous_abs.continuousAt.eventually (Iio_mem_nhds hx)
  exact hNear.mono fun y hy => by
    rw [semicircleDensity,max_eq_left (four_sub_sq_pos_of_abs_lt_two hy).le]

theorem hasDerivAt_deriv_semicircleDensity_native {x : ℝ} (hx : |x| < 2) :
    HasDerivAt (deriv semicircleDensity) (-2/(Real.pi*(Real.sqrt (4-x^2))^3)) x := by
  let r := fun e : ℝ => Real.sqrt (4-e^2)
  have hR := four_sub_sq_pos_of_abs_lt_two hx
  have hr : 0 < r x := Real.sqrt_pos.mpr hR
  have hTop : HasDerivAt (fun e : ℝ => -e) (-1 : ℝ) x := by
    have h := (hasDerivAt_id x).neg
    have he : (-(id : ℝ → ℝ)) = fun e => -e := by funext y; rfl
    rwa [he] at h
  have hBot : HasDerivAt (fun e => (2*Real.pi)*r e) ((2*Real.pi)*(-x/r x)) x :=
    (hasDerivAt_semicircleRadical hx).const_mul _
  have h := hTop.div hBot (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hr.ne')
  have hAlg : ((-1 : ℝ)*((2*Real.pi)*r x)-(-x)*((2*Real.pi)*(-x/r x)))/
      ((2*Real.pi)*r x)^2 = -2/(Real.pi*(r x)^3) := by
    have hSq : (r x)^2=4-x^2 := Real.sq_sqrt hR.le
    field_simp [hr.ne',Real.pi_pos.ne']
    linear_combination -hSq
  rw [hAlg] at h
  apply h.congr_of_eventuallyEq
  have hNear : ∀ᶠ y : ℝ in 𝓝 x, |y| < 2 :=
    continuous_abs.continuousAt.eventually (Iio_mem_nhds hx)
  exact hNear.mono fun y hy => (hasDerivAt_semicircleDensity_native hy).deriv

/-- Uniform semicircle density and first two derivative bounds on the
fixed unit bulk window. -/
theorem semicircleDensity_derivative_bounds_unit {x : ℝ} (hx : |x| ≤ 1) :
    1/(2*Real.pi) ≤ semicircleDensity x ∧ semicircleDensity x ≤ 1/Real.pi ∧
      DifferentiableAt ℝ semicircleDensity x ∧ DifferentiableAt ℝ (deriv semicircleDensity) x ∧
      |deriv semicircleDensity x| ≤ 1 ∧ |deriv (deriv semicircleDensity) x| ≤ 1 := by
  have hx₂ : |x| < 2 := hx.trans_lt (by norm_num)
  have hR := four_sub_sq_pos_of_abs_lt_two hx₂
  let r := Real.sqrt (4-x^2)
  have hr : 0 < r := Real.sqrt_pos.mpr hR
  have hSq : r^2=4-x^2 := Real.sq_sqrt hR.le
  have hX : x^2 ≤ 1 := by
    have h := (sq_le_sq₀ (abs_nonneg x) (by norm_num : 0 ≤ (1 : ℝ))).mpr hx
    simpa only [sq_abs,one_pow] using h
  have hR₀ : 1 ≤ r := by
    by_contra! h
    nlinarith only [hSq,hX,mul_nonneg (sub_nonneg.mpr h.le) hr.le]
  have hR₁ : r ≤ 2 := by
    by_contra! h
    nlinarith only [hSq,sq_nonneg x,mul_pos (sub_pos.mpr h) (by positivity : 0 < r+2)]
  have h1 := hasDerivAt_semicircleDensity_native hx₂
  have h2 := hasDerivAt_deriv_semicircleDensity_native hx₂
  have hPos : 0 < 2*Real.pi := by positivity
  have hρ : semicircleDensity x = r/(2*Real.pi) := by
    rw [semicircleDensity,max_eq_left hR.le]
  refine ⟨?_,?_,h1.differentiableAt,h2.differentiableAt,?_,?_⟩
  · rw [hρ]
    exact div_le_div_of_nonneg_right hR₀ hPos.le
  · rw [hρ]
    exact (div_le_div_of_nonneg_right hR₁ hPos.le).trans_eq (by ring)
  · rw [h1.deriv,abs_div,abs_neg,abs_of_pos (mul_pos hPos hr)]
    apply (div_le_one (mul_pos hPos hr)).2
    have hP : 1 ≤ 2*Real.pi := by linarith only [Real.pi_gt_three]
    exact hx.trans (hP.trans (le_mul_of_one_le_right hPos.le hR₀))
  · rw [h2.deriv,abs_div,abs_neg,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
      abs_of_pos (mul_pos Real.pi_pos (pow_pos hr _))]
    apply (div_le_one (mul_pos Real.pi_pos (pow_pos hr _))).2
    exact (show (2 : ℝ) ≤ Real.pi from by linarith only [Real.pi_gt_three]).trans
      (le_mul_of_one_le_right Real.pi_pos.le (one_le_pow₀ hR₀))

end LevyProbe
