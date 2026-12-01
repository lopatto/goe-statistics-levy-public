module

public import Gaussian.SymmetricResolventPrimitives
public import Gaussian.SquaredResolventTail

/-! Upper imaginary bounds from a bounded continuous core and a Poisson tail anchor. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

theorem spectralCauchyKernel_im_eq_height_mul_norm_sq {w : ℂ} (hw : 0 < w.im) (x : ℝ) :
    (spectralCauchyKernel w x).im = w.im*‖spectralCauchyKernel w x‖^2 := by
  rw [spectralCauchyKernel_im,spectralCauchyKernel,norm_inv,inv_pow,div_eq_mul_inv]

/-- A starting law with bounded central density and a bounded imaginary
transform at the cutoff has uniformly bounded Poisson averages below that cutoff. -/
theorem im_spectralMeasureStieltjes_le_of_density_core
    (μ : Measure ℝ) [IsFiniteMeasure μ] {w : ℂ} (hw : 0 < w.im)
    {r C U : ℝ} (hr : 0 < r) (hwR : w.im ≤ r) (hC : 0 ≤ C)
    (ρ : ℝ → ℝ) (hρ : ContinuousOn ρ (Icc (w.re-r) (w.re+r)))
    (hBox : ∀ x ∈ Icc (w.re-r) (w.re+r), ρ x ≤ C)
    (hCore : (∫ x in Icc (w.re-r) (w.re+r), (spectralCauchyKernel w x).im ∂μ) =
      ∫ x in Icc (w.re-r) (w.re+r), ρ x*(spectralCauchyKernel w x).im)
    (hAnchor : (spectralMeasureStieltjes μ ⟨w.re,r⟩).im ≤ U) :
    (spectralMeasureStieltjes μ w).im ≤ C*Real.pi+2*U := by
  let J := Icc (w.re-r) (w.re+r)
  let f := spectralCauchyKernel w
  let g := spectralCauchyKernel (⟨w.re,r⟩ : ℂ)
  let F := fun x => (f x).im
  let G := fun x => (g x).im
  have hF := integrable_spectralCauchyKernel μ hw
  have hI : Integrable F μ := Complex.imCLM.integrable_comp hF
  have hV : IntegrableOn f J volume :=
    (continuous_spectralCauchyKernel hw).continuousOn.integrableOn_compact isCompact_Icc
  have hCoreCont : ContinuousOn (fun x => ρ x*F x) J :=
    hρ.mul (Complex.continuous_im.comp (continuous_spectralCauchyKernel hw)).continuousOn
  have hρI : IntegrableOn (fun x => ρ x*F x) J volume :=
    hCoreCont.integrableOn_compact isCompact_Icc
  have hIn : (∫ x in J, F x ∂μ) ≤ C*Real.pi := by
    change (∫ x in Icc (w.re-r) (w.re+r), (f x).im ∂μ) ≤ _
    rw [hCore]
    have hInt : IntegrableOn F J volume := Complex.imCLM.integrable_comp hV
    have hReal : (∫ x in J, F x) = (∫ x in J, f x).im := integral_im hV
    have hInterval : (∫ x in J, f x) = ∫ x in w.re-r..w.re+r, f x := by
      unfold J
      rw [intervalIntegral.integral_of_le (by linarith only [hr]),integral_Icc_eq_integral_Ioc]
    have hNorm : (∫ x in J, F x) ≤ Real.pi := by
      rw [hReal,hInterval]
      exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
        (norm_integral_spectralCauchyKernel_symmetric_le_pi hw r)
    refine (setIntegral_mono_on hρI (hInt.const_mul C) measurableSet_Icc fun x hx =>
      mul_le_mul_of_nonneg_right (hBox x hx) (im_spectralCauchyKernel_nonneg hw.le x)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hNorm hC
  have hIg : Integrable G μ :=
    Complex.imCLM.integrable_comp (integrable_spectralCauchyKernel μ (z := ⟨w.re,r⟩) hr)
  have hIout : (∫ x in Jᶜ, F x ∂μ) ≤ 2*U := by
    have hBound (x : ℝ) (hx : x ∈ Jᶜ) : F x ≤ 2*G x := by
      have hDist : r ≤ |x-w.re| := by
        by_contra! hh
        apply hx
        rcases abs_lt.mp hh with ⟨h₁,h₂⟩
        exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
      change (f x).im ≤ 2*(g x).im
      rw [spectralCauchyKernel_im_eq_height_mul_norm_sq hw]
      have hK := norm_spectralCauchyKernel_sq_le_im_height_of_radius_le hw hr hDist
      calc
        _ ≤ w.im*((2/r)*(g x).im) := mul_le_mul_of_nonneg_left hK hw.le
        _ ≤ r*((2/r)*(g x).im) := mul_le_mul_of_nonneg_right hwR
          (mul_nonneg (by positivity) (im_spectralCauchyKernel_nonneg (w := ⟨w.re,r⟩) hr.le x))
        _ = _ := by field_simp [hr.ne']
    refine (setIntegral_mono_on hI.integrableOn (hIg.const_mul 2).integrableOn
      measurableSet_Icc.compl hBound).trans ?_
    refine (setIntegral_le_integral (hIg.const_mul 2) (ae_of_all _ fun x =>
      mul_nonneg (by norm_num) (im_spectralCauchyKernel_nonneg (w := ⟨w.re,r⟩) hr.le x))).trans ?_
    rw [integral_const_mul,show (∫ x, G x ∂μ) =
      (spectralMeasureStieltjes μ ⟨w.re,r⟩).im from
        integral_im (integrable_spectralCauchyKernel μ (z := ⟨w.re,r⟩) hr)]
    exact mul_le_mul_of_nonneg_left hAnchor (by norm_num)
  have hEquals : (∫ x, F x ∂μ) = (spectralMeasureStieltjes μ w).im := integral_im hF
  rw [← hEquals,← integral_add_compl (s := J) measurableSet_Icc hI]
  exact add_le_add hIn hIout

end LevyProbe
