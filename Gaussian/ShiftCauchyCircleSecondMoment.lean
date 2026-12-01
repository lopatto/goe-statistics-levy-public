module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.CircleAverage

/-! Cauchy's derivative estimate with the circle's square mean. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Real Set
open scoped Real

namespace LevyProbe

private theorem circleAverage_sq_le_circleAverage_sq_fun
    {f : ℂ → ℝ} {z : ℂ} {R : ℝ} (hR : 0 < R) (hf : ContinuousOn f (sphere z R)) :
    (circleAverage f z R)^2 ≤ circleAverage (fun w => (f w)^2) z R := by
  let b := circleAverage f z R
  let p (w : ℂ) := 2*b*f w
  have hg (w : ℂ) : (f w-b)^2 = f w^2-p w+b^2 := by unfold p; ring
  have h₀ := circleAverage_nonneg_of_nonneg (c := z) (R := R) (f := fun w => (f w-b)^2)
    (fun _ _ => sq_nonneg _)
  simp only [hg] at h₀
  have h₁ : CircleIntegrable (fun w => f w^2) z R := (hf.pow 2).circleIntegrable hR.le
  have h₂ : CircleIntegrable p z R := (continuousOn_const.mul hf).circleIntegrable hR.le
  have hp : circleAverage p z R = 2*b^2 := by
    change circleAverage (fun w => (2*b) • f w) z R = _
    rw [circleAverage_fun_smul,smul_eq_mul]
    change (2*b)*b = _
    ring
  change 0 ≤ circleAverage (((fun w => f w^2) - p) + (fun _ => b^2)) z R at h₀
  rw [circleAverage_add (h₁.sub h₂) (continuousOn_const.circleIntegrable hR.le),
    circleAverage_sub h₁ h₂,hp,circleAverage_const] at h₀
  change b^2 ≤ _
  linarith only [h₀]

/-- The squared derivative at the center of a holomorphic disk is bounded
by the mean squared boundary values divided by the radius squared. -/
theorem norm_deriv_sq_le_circleAverage_norm_sq
    {f : ℂ → ℂ} {z : ℂ} {R : ℝ} (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball z R)) :
    ‖deriv f z‖^2 ≤ circleAverage (fun w => ‖f w‖^2) z R/R^2 := by
  let g (w : ℂ) := (w-z)⁻¹*f w
  have he : circleAverage g z R = deriv f z := by
    rw [circleAverage_eq_circleIntegral hR.ne']
    have hEq (w : ℂ) : (w-z)⁻¹ • g w = (1/(w-z)^2) • f w := by
      simp only [g,smul_eq_mul,one_div,pow_two,mul_inv_rev,mul_assoc]
    simp only [hEq]
    rw [DiffContOnCl.deriv_eq_smul_circleIntegral hR hf,inv_smul_smul₀]
    simp [Real.pi_ne_zero,Complex.I_ne_zero]
  have hNorm : circleAverage (fun w => ‖g w‖) z R =
      R⁻¹*circleAverage (fun w => ‖f w‖) z R := by
    rw [← smul_eq_mul,← circleAverage_fun_smul]
    apply circleAverage_congr_sphere
    intro w hw
    have h := mem_sphere_iff_norm.1 hw
    simp only [g,norm_mul,norm_inv,h,abs_of_pos hR,smul_eq_mul]
  have h := (norm_circleAverage_le_circleAverage_norm (f := g) (c := z) (R := R))
  rw [he,hNorm] at h
  have hJ := circleAverage_sq_le_circleAverage_sq_fun hR
    (hf.continuousOn_ball.mono sphere_subset_closedBall).norm
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow,inv_pow,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hJ (inv_nonneg.mpr (sq_nonneg R))

end LevyProbe
