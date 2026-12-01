module

public import Gaussian.SquaredResolventTaylorBound
public import Gaussian.SquaredResolventTail

/-! Height-independent weighted squared-resolvent estimates from the density profile. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- A quadratic Taylor remainder in the central physical density and one
Poisson bound at the cutoff control the whole weighted second resolvent moment. -/
theorem norm_integral_weighted_affineSpectralKernel_sq_le_of_taylor_core
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    {D : ℝ} (hD₀ : 0 ≤ D) (hD : ∀ᵐ x ∂μ, |speed x| ≤ D) (a : ℝ)
    {w : ℂ} (hw : 0 < w.im) {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (g : ℝ → ℂ) (g₀ g₁ : ℂ) (hG : ContinuousOn g (Icc (w.re-r) (w.re+r)))
    (hTaylor : ∀ x ∈ Icc (w.re-r) (w.re+r),
      ‖g x-g₀-g₁*((x-w.re : ℝ):ℂ)‖ ≤ M*|x-w.re|^2)
    (hCore : (∫ x in (affineSpectralPosition base speed a) ⁻¹' Icc (w.re-r) (w.re+r),
      (speed x:ℂ)*(affineSpectralKernel base speed a w x)^2 ∂μ) =
      ∫ E in w.re-r..w.re+r, g E*(spectralCauchyKernel w E)^2) :
    ‖∫ x, (speed x:ℂ)*(affineSpectralKernel base speed a w x)^2 ∂μ‖ ≤
      ‖g₀‖*(2/r)+‖g₁‖*(Real.pi+2)+2*r*M+
      (2*D/r)*(spectralMeasureStieltjes (μ.map (affineSpectralPosition base speed a))
        ⟨w.re,r⟩).im := by
  let I := affineSpectralPosition base speed a ⁻¹' Icc (w.re-r) (w.re+r)
  let f := fun x => (speed x:ℂ)*(affineSpectralKernel base speed a w x)^2
  have hI : MeasurableSet I := measurable_affineSpectralPosition hBase hSpeed a measurableSet_Icc
  have hf : Integrable f μ := by
    simpa only [f,pow_two] using
      integrable_affineSpectralKernel_weighted_product μ hBase hSpeed hD a a hw hw
  change ‖∫ x, f x ∂μ‖ ≤ _
  rw [← integral_add_compl hI hf]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · change ‖∫ x in affineSpectralPosition base speed a ⁻¹' Icc (w.re-r) (w.re+r), f x ∂μ‖ ≤ _
    unfold f
    rw [hCore]
    exact norm_intervalIntegral_mul_spectralCauchyKernel_sq_le_of_taylor hw hr hM g g₀ g₁ hG hTaylor
  · exact norm_integral_weighted_affineSpectralKernel_sq_outside_le μ hBase hSpeed hD₀ hD a hw hr

/-- The source's density scale gives a (1/r) squared-resolvent bound
uniformly as the internal complex height approaches zero. -/
theorem norm_integral_weighted_affineSpectralKernel_sq_le_inv_radius
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    {D : ℝ} (hD₀ : 0 ≤ D) (hD : ∀ᵐ x ∂μ, |speed x| ≤ D) (a : ℝ)
    {w : ℂ} (hw : 0 < w.im) {r C U : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (g : ℝ → ℂ) (g₀ g₁ : ℂ) (hG : ContinuousOn g (Icc (w.re-r) (w.re+r)))
    (hg₀ : ‖g₀‖ ≤ C) (hg₁ : ‖g₁‖ ≤ C/r)
    (hTaylor : ∀ x ∈ Icc (w.re-r) (w.re+r),
      ‖g x-g₀-g₁*((x-w.re : ℝ):ℂ)‖ ≤ (C/r^2)*|x-w.re|^2)
    (hAnchor : (spectralMeasureStieltjes (μ.map (affineSpectralPosition base speed a))
      ⟨w.re,r⟩).im ≤ U)
    (hCore : (∫ x in (affineSpectralPosition base speed a) ⁻¹' Icc (w.re-r) (w.re+r),
      (speed x:ℂ)*(affineSpectralKernel base speed a w x)^2 ∂μ) =
      ∫ E in w.re-r..w.re+r, g E*(spectralCauchyKernel w E)^2) :
    ‖∫ x, (speed x:ℂ)*(affineSpectralKernel base speed a w x)^2 ∂μ‖ ≤
      (C*(Real.pi+6)+2*D*U)/r := by
  refine (norm_integral_weighted_affineSpectralKernel_sq_le_of_taylor_core μ hBase hSpeed
    hD₀ hD a hw hr (div_nonneg hC (sq_nonneg _)) g g₀ g₁ hG hTaylor hCore).trans ?_
  calc
    _ ≤ C*(2/r)+(C/r)*(Real.pi+2)+2*r*(C/r^2)+(2*D/r)*U :=
      add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hg₀ (by positivity))
        (mul_le_mul_of_nonneg_right hg₁ (by positivity))) le_rfl)
        (mul_le_mul_of_nonneg_left hAnchor (by positivity))
    _ = _ := by field_simp [hr.ne']; ring

end LevyProbe
