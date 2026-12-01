module

public import Gaussian.SymmetricResolventPrimitives

/-! A height-independent bound for a local squared-resolvent integral
when its weight has a first-order Taylor expansion. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Interval

namespace LevyProbe

theorem norm_intervalIntegral_mul_spectralCauchyKernel_sq_le_of_taylor
    {w : ℂ} (hw : 0 < w.im) {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (g : ℝ → ℂ) (g₀ g₁ : ℂ) (hG : ContinuousOn g (Icc (w.re-r) (w.re+r)))
    (hTaylor : ∀ x ∈ Icc (w.re-r) (w.re+r),
      ‖g x-g₀-g₁*((x-w.re : ℝ):ℂ)‖ ≤ M*|x-w.re|^2) :
    ‖∫ x in w.re-r..w.re+r, g x*(spectralCauchyKernel w x)^2‖ ≤
      ‖g₀‖*(2/r)+‖g₁‖*(Real.pi+2)+2*r*M := by
  let a := w.re-r
  let b := w.re+r
  let f := spectralCauchyKernel w
  let lin := fun x : ℝ => ((x-w.re : ℝ):ℂ)
  let rem := fun x => g x-g₀-g₁*lin x
  have hab : a ≤ b := by unfold a b; linarith only [hr]
  have hC : Continuous f := continuous_spectralCauchyKernel hw
  have hLin : Continuous lin := Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)
  have hRem : ContinuousOn rem (Icc a b) :=
    (hG.sub continuousOn_const).sub (hLin.continuousOn.const_mul _)
  have hInt0 : IntervalIntegrable (fun x => g₀*(f x)^2) volume a b :=
    ((hC.pow 2).const_mul g₀).intervalIntegrable a b
  have hInt1 : IntervalIntegrable (fun x => g₁*(lin x*(f x)^2)) volume a b :=
    ((hLin.mul (hC.pow 2)).const_mul g₁).intervalIntegrable a b
  have hIntR : IntervalIntegrable (fun x => rem x*(f x)^2) volume a b := by
    have hc : ContinuousOn (fun x => rem x*(f x)^2) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact hRem.mul (hC.pow 2).continuousOn
    exact hc.intervalIntegrable
  have hBound : ‖∫ x in a..b, rem x*(f x)^2‖ ≤ 2*r*M := by
    have hNorm (x : ℝ) (hx : x ∈ uIoc a b) : ‖rem x*(f x)^2‖ ≤ M := by
      have hx' : x ∈ Icc a b := by simpa only [uIcc_of_le hab] using uIoc_subset_uIcc hx
      have hX := Complex.abs_re_le_norm ((x : ℂ)-w)
      rw [Complex.sub_re,Complex.ofReal_re] at hX
      have hSq : |x-w.re|^2 ≤ ‖(x : ℂ)-w‖^2 :=
        (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hX
      have hPole := hw.trans_le (le_norm_pole_sub_of_im_pos hw x)
      have hR : ‖rem x‖ ≤ M*|x-w.re|^2 := hTaylor x hx'
      rw [norm_mul,norm_pow,show ‖f x‖ = ‖(x : ℂ)-w‖⁻¹ from norm_inv _,
        inv_pow]
      calc
        _ ≤ M*|x-w.re|^2*(‖(x : ℂ)-w‖^2)⁻¹ :=
          mul_le_mul_of_nonneg_right hR (by positivity)
        _ ≤ M*‖(x : ℂ)-w‖^2*(‖(x : ℂ)-w‖^2)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hM) (by positivity)
        _ = M := by field_simp [hPole.ne']
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const hNorm
    refine hbnd.trans_eq ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    unfold a b
    ring
  have hDecomp :
      (∫ x in a..b, g x*(f x)^2) =
        g₀*(∫ x in a..b, (f x)^2)+g₁*(∫ x in a..b, lin x*(f x)^2)+
          ∫ x in a..b, rem x*(f x)^2 := by
    calc
      _ = ∫ x in a..b, g₀*(f x)^2+g₁*(lin x*(f x)^2)+rem x*(f x)^2 := by
        apply intervalIntegral.integral_congr
        intro x _
        unfold rem
        ring
      _ = _ := by
        have hBoth : IntervalIntegrable (fun x => g₀*(f x)^2+g₁*(lin x*(f x)^2)) volume a b :=
          hInt0.add hInt1
        rw [intervalIntegral.integral_add hBoth hIntR,intervalIntegral.integral_add hInt0 hInt1,
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  change ‖∫ x in a..b, g x*(f x)^2‖ ≤ _
  rw [hDecomp]
  refine (norm_add_le _ _).trans (add_le_add ?_ hBound)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (norm_integral_spectralCauchyKernel_sq_symmetric_le hw hr)
      (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_integral_centered_mul_spectralCauchyKernel_sq_symmetric_le hw r)
      (norm_nonneg _))

end LevyProbe
