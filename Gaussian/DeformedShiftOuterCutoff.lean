module

public import Gaussian.ShiftCompactPrimitivePhysical
public import Gaussian.ShiftCompactPrimitiveBounds

/-! A growing outer radius makes the second derivative away from the
native energy chart negligible while preserving the primitive on the spectrum. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Topology

namespace LevyProbe

/-- The outer cutoff has mass proportional to its radius, fixed first
derivative L¹ mass, and reciprocal-radius second derivative L¹ mass. -/
theorem integral_abs_derivs_scaledShiftCutoff {R : ℝ} (hR : 0 < R) :
    let θ := scaledShiftCutoff R
    (∫ x, |θ x|) = R*(∫ x, |unitShiftBump x|) ∧
      (∫ x, |deriv θ x|) = ∫ x, |deriv unitShiftBump x| ∧
      (∫ x, |deriv (deriv θ) x|) = R⁻¹*(∫ x, |deriv (deriv unitShiftBump) x|) := by
  have hEq : scaledShiftCutoff R = fun x => unitShiftBump (R⁻¹*x) := by
    funext x
    simp only [scaledShiftCutoff,div_eq_mul_inv,mul_comm]
  rw [hEq]
  simpa only [inv_inv] using integral_abs_derivs_comp_mul_left_real (inv_pos.mpr hR) unitShiftBump

/-- Outside the inner derivative support, only the distant cutoff
contributes to the native phase's second derivative. -/
theorem abs_compactCutoffShiftPrimitive_secondDerivative_le_of_inner_zero
    {θ χ p : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hχ : ContDiff ℝ ∞ χ) (hps : ContDiff ℝ ∞ p)
    (hχRange : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hp : Integrable p) (hp₀ : ∀ x, 0 ≤ p x) (hMass : (∫ x, p x) = 1)
    {x : ℝ} (hχx : χ x = 0) (hχ'x : deriv χ x = 0) :
    |deriv (deriv (compactCutoffShiftPrimitive θ χ p)) x| ≤ |deriv (deriv θ) x| := by
  have hP : |cutoffShiftPrimitive χ p x| ≤ 1 :=
    (abs_cutoffShiftPrimitive_le_integral_profile hχ.continuous.measurable hχRange hp hp₀ x).trans_eq hMass
  rw [deriv_deriv_compactCutoffShiftPrimitive hθ hχ hps]
  simp only [hχx,hχ'x,zero_mul,mul_zero,add_zero,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hP

/-- Applying the normalized primitive bounds to the outer collar gives
exact `R^(-1)` mass for the distant second derivative. -/
theorem integral_abs_compactCutoffShiftPrimitive_secondDerivative_far_le
    {χ p : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hps : ContDiff ℝ ∞ p)
    (hχRange : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hp : Integrable p) (hp₀ : ∀ x, 0 ≤ p x) (hMass : (∫ x, p x) = 1)
    {R : ℝ} (hR : 0 < R) {S : Set ℝ} (hS : MeasurableSet S)
    (hFar : ∀ x ∈ S, χ x = 0 ∧ deriv χ x = 0) :
    let θ := scaledShiftCutoff R
    let f := compactCutoffShiftPrimitive θ χ p
    (∫ x in S, |deriv (deriv f) x|) ≤ R⁻¹*(∫ x, |deriv (deriv unitShiftBump) x|) := by
  intro θ f
  have hθ : ContDiff ℝ ∞ θ := contDiff_scaledShiftCutoff R
  have hf : ContDiff ℝ ∞ f := contDiff_compactCutoffShiftPrimitive hθ hχ hps
  have hθ₂ := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hθ).2).2.continuous
  have hf₂ := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2.continuous
  have hθC : HasCompactSupport θ := hasCompactSupport_scaledShiftCutoff hR
  have hfC := hasCompactSupport_compactCutoffShiftPrimitive hθC χ p
  have hθI : Integrable (fun x => |deriv (deriv θ) x|) := hθ₂.abs.integrable_of_hasCompactSupport hθC.deriv.deriv.abs
  have hfI : Integrable (fun x => |deriv (deriv f) x|) := hf₂.abs.integrable_of_hasCompactSupport hfC.deriv.deriv.abs
  calc
    _ ≤ ∫ x in S, |deriv (deriv θ) x| := setIntegral_mono_on hfI.integrableOn hθI.integrableOn hS
      fun x hx => abs_compactCutoffShiftPrimitive_secondDerivative_le_of_inner_zero hθ hχ hps
        hχRange hp hp₀ hMass (hFar x hx).1 (hFar x hx).2
    _ ≤ ∫ x, |deriv (deriv θ) x| := setIntegral_le_integral hθI (ae_of_all _ fun _ => abs_nonneg _)
    _ = _ := (integral_abs_derivs_scaledShiftCutoff hR).2.2

end LevyProbe
