module

public import Gaussian.SpectralMeasureUniformStability

/-! The source reciprocal (initial time plus external height) derivative scale. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- The height-uniform Taylor estimate and the Ward estimate combine at
all external heights, including the physical real boundary. -/
theorem norm_subordination_spatial_derivative_le_reciprocal_sum
    (μ : Measure ℝ) [IsFiniteMeasure μ] {w : ℂ} (hw : 0 < w.im)
    {t t₀ η A U b : ℝ} (ht₀ : 0 < t₀) (hη : 0 ≤ η) (hHeight : η ≤ w.im) (hb : 0 < b)
    (hTaylor : ‖∫ x, (spectralCauchyKernel w x)^2 ∂μ‖ ≤ A/t₀)
    (hIm : (spectralMeasureStieltjes μ w).im ≤ U)
    (hStable : b ≤ ((1 : ℂ)-(t : ℂ)*∫ x, (spectralCauchyKernel w x)^2 ∂μ).re) :
    let K := ∫ x, (spectralCauchyKernel w x)^2 ∂μ
    ‖K/(1-(t : ℂ)*K)‖ ≤ ((A+U)/b)/(t₀+η) := by
  intro K
  have hOne : t₀*‖K‖ ≤ A := (le_div_iff₀' ht₀).mp hTaylor
  have hTwo : η*‖K‖ ≤ U := by
    have hW := (le_div_iff₀' hw).mp (norm_integral_spectralCauchyKernel_sq_le_im_div μ hw)
    exact ((mul_le_mul_of_nonneg_right hHeight (norm_nonneg K)).trans hW).trans hIm
  have hT : 0 < t₀+η := add_pos_of_pos_of_nonneg ht₀ hη
  have hK : ‖K‖ ≤ (A+U)/(t₀+η) := (le_div_iff₀' hT).mpr (by
    rw [add_mul]
    exact add_le_add hOne hTwo)
  have hDen : b ≤ ‖(1 : ℂ)-(t : ℂ)*K‖ := hStable.trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [norm_div]
  exact ((div_le_div_of_nonneg_right hK (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left ((norm_nonneg _).trans hK) hb hDen)).trans_eq (by ring)

/-- The spatial derivative of the physical free transform has the LSY
height-dependent bound wherever the reference pole and slope estimates hold. -/
theorem hasDerivAt_spectralMeasure_fixed_height_bound
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {J : Set ℝ} (hJ : IsOpen J)
    {E t t₀ η A U b : ℝ} (hE : E ∈ J) (ht : 0 < t) (ht₀ : 0 < t₀) (hη : 0 ≤ η)
    (hb : 0 < b) {m : ℝ → ℂ} (hC : ContinuousWithinAt m J E)
    (hM : ∀ x ∈ J, m x = spectralMeasureStieltjes μ ((x : ℂ)+(η : ℂ)*Complex.I+(t : ℂ)*m x))
    (hm : 0 < (m E).im) (hIm : (m E).im ≤ U) :
    let w := (E : ℂ)+(η : ℂ)*Complex.I+(t : ℂ)*m E
    let K := ∫ x, (spectralCauchyKernel w x)^2 ∂μ
    ‖K‖ ≤ A/t₀ → b ≤ ((1 : ℂ)-(t : ℂ)*K).re →
    HasDerivAt m (K/(1-(t : ℂ)*K)) E ∧
      ‖K/(1-(t : ℂ)*K)‖ ≤ ((A+U)/b)/(t₀+η) := by
  intro w K hTaylor hStable
  have hY : w.im = η+t*(m E).im := by
    simp only [w,Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,Complex.I_im,mul_one,zero_add]
  have hw : 0 < w.im := by rw [hY]; exact add_pos_of_nonneg_of_pos hη (mul_pos ht hm)
  have hHeight : η ≤ w.im := by rw [hY]; exact le_add_of_nonneg_right (mul_nonneg ht.le hm.le)
  have hD := hasDerivWithinAt_spectralMeasure_fixed_height μ hE ht hη hC hM hw
  have hUpper : (spectralMeasureStieltjes μ w).im ≤ U := (congrArg Complex.im (hM E hE)).symm.le.trans hIm
  exact ⟨hD.hasDerivAt (hJ.mem_nhds hE),
    norm_subordination_spatial_derivative_le_reciprocal_sum μ hw ht₀ hη hHeight hb hTaylor hUpper hStable⟩

end LevyProbe
