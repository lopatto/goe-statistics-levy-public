module

public import Gaussian.InterpolationReferencePoissonBounds
public import Gaussian.PhysicalReferenceDerivativeScale
public import Gaussian.FreeSpectralMeasureHolomorphic
import Gaussian.SpectralMeasureComplexLipschitz

/-! The physically shifted mixed law inherits the initial pole bounds at every local height.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- The initial pole estimates yield the physical bounds A.34–A.36 and A.38
at any positive-time physical root, including the real boundary. -/
theorem interpolationPhysicalRoot_bounds
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {t t₀ E η G r H B U c C : ℝ}
    (ht : 0 < t) (ht₀ : 0 < t₀) (hη : 0 ≤ η) (hTop : η+Real.sqrt t ≤ H)
    (hr : 0 < r) (hrG : r ≤ G) (hEC : |E|+Real.sqrt t ≤ G)
    (hc : 0 < c) (hC : 0 < C) (hB : 0 ≤ B) (hSmall : t*B ≤ 1/4)
    {m : ℂ} (hm : 0 < m.im) :
    let z := (E : ℂ)+(η : ℂ)*Complex.I
    let w := z+(t : ℂ)*m
    spectralMeasureStieltjes μ w = m →
    (∀ v : ℂ, 0 < v.im → |v.re-E| ≤ Real.sqrt t →
      (spectralMeasureStieltjes μ v).im ≤ U ∧ ‖∫ x, (spectralCauchyKernel v x)^2 ∂μ‖ ≤ B) →
    (∀ v : ℂ, |v.re-E| ≤ Real.sqrt t → ∀ u ∈ Ioc (0 : ℝ) r,
      c*u ≤ μ.real (Icc (v.re-u) (v.re+u))) →
    (∀ u ∈ Icc G H, C ≤ (spectralMeasureStieltjes μ ⟨0,u⟩).im) →
    let c₀ := min (c*r/(2*G)) (C/3)
    let K := ∫ x, (spectralCauchyKernel w x)^2 ∂μ
    0 < c₀ ∧ c₀ ≤ m.im ∧ m.im ≤ U ∧ (3/4 : ℝ) ≤ ((1 : ℂ)-(t : ℂ)*K).re ∧
      ‖(1 : ℂ)-(t : ℂ)*K‖ ≤ 5/4 ∧ t^2*‖∫ x, (spectralCauchyKernel w x)^3 ∂μ‖ ≤ c₀⁻¹ ∧
      ‖K/(1-(t : ℂ)*K)‖ ≤ ((B*t₀+U)/(3/4))/(t₀+η) := by
  intro z w hFixed hPole hMass hAnchor c₀ K
  have hz : z.im = η := by simp [z,Complex.mul_im]
  have hzr : z.re = E := by simp [z,Complex.mul_re]
  have hwH : w.im = η+t*m.im := by simp only [w,Complex.add_im,Complex.im_ofReal_mul,hz]
  have hw : 0 < w.im := by rw [hwH]; exact add_pos_of_nonneg_of_pos hη (mul_pos ht hm)
  have hwη : η ≤ w.im := by rw [hwH]; exact le_add_of_nonneg_right (mul_nonneg ht.le hm.le)
  have hShift : ‖w-z‖ ≤ Real.sqrt t := by
    unfold w
    rw [add_sub_cancel_left]
    exact norm_subordination_shift_le_sqrt μ ht (hz.symm ▸ hη) hm hFixed
  have hEnergy : |w.re-E| ≤ Real.sqrt t := by
    rw [← hzr,← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hShift
  have hMax : w.im ≤ H := by
    have h := ((le_abs_self _).trans (Complex.abs_im_le_norm (w-z))).trans hShift
    rw [Complex.sub_im,hz] at h
    linarith only [h,hTop]
  have hR : |w.re| ≤ G := by
    have h := abs_sub_le w.re E 0
    simp only [sub_zero] at h
    linarith only [h,hEnergy,hEC]
  have hG : 0 < G := hr.trans_le hrG
  have hc₀ : 0 < c₀ := lt_min (by positivity : 0 < c*r/(2*G)) (by positivity)
  have hLow := min_le_im_spectralMeasureStieltjes_of_mass_and_anchors μ hw hr hrG hMax hR
    hc.le (hMass w hEnergy) hAnchor
  rw [hFixed] at hLow
  have hAt := hPole w hw hEnergy
  have hU : m.im ≤ U := by simpa only [hFixed] using hAt.1
  have hNorm : ‖(t : ℂ)*K‖ ≤ 1/4 := by
    rw [norm_mul,Complex.norm_of_nonneg ht.le]
    exact (mul_le_mul_of_nonneg_left hAt.2 ht.le).trans hSmall
  have hStable : (3/4 : ℝ) ≤ ((1 : ℂ)-(t : ℂ)*K).re := by
    rw [Complex.sub_re,Complex.one_re]
    linarith only [((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hNorm]
  have hBound : ‖(1 : ℂ)-(t : ℂ)*K‖ ≤ 5/4 := by
    exact ((norm_sub_le _ _).trans (add_le_add (le_of_eq norm_one) hNorm)).trans_eq (by norm_num)
  have hCubic := norm_time_sq_mul_integral_spectralCauchyKernel_cube_le μ ht hc₀
    (hz.symm ▸ hη) (show w = z+(t : ℂ)*m by rfl) hFixed.symm hLow
  have hScaled : ‖K‖ ≤ B*t₀/t₀ := by
    rw [mul_div_cancel_right₀ B ht₀.ne']
    exact hAt.2
  have hDerivative := norm_subordination_spatial_derivative_le_reciprocal_sum μ hw ht₀ hη hwη
    (show 0 < (3/4 : ℝ) by norm_num) hScaled hAt.1 hStable
  exact ⟨hc₀,hLow,hU,hStable,hBound,hCubic,hDerivative⟩

/-- Subordination with a uniformly small variance times pole slope carries
any two points of the closed physical corridor with Lipschitz constant 2B. -/
theorem norm_physicalReference_sub_le_of_pole_segment
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {z₀ z₁ m₀ m₁ : ℂ} {t B : ℝ}
    (ht : 0 ≤ t) (hB : 0 ≤ B) (hSmall : t*B ≤ 1/2) :
    let w₀ := z₀+(t : ℂ)*m₀
    let w₁ := z₁+(t : ℂ)*m₁
    0 < w₀.im → 0 < w₁.im →
    spectralMeasureStieltjes μ w₀ = m₀ → spectralMeasureStieltjes μ w₁ = m₁ →
    (∀ r ∈ Icc (0 : ℝ) 1,
      ‖∫ x, (spectralCauchyKernel (w₀+(r : ℂ)*(w₁-w₀)) x)^2 ∂μ‖ ≤ B) →
    ‖m₁-m₀‖ ≤ 2*B*‖z₁-z₀‖ := by
  intro w₀ w₁ hw₀ hw₁ hFix₀ hFix₁ hPoll
  have h := norm_spectralMeasureStieltjes_sub_le_of_segment_bound μ hw₁ hw₀ B hPoll
  rw [hFix₀,hFix₁] at h
  have hW : w₁-w₀ = (z₁-z₀)+(t : ℂ)*(m₁-m₀) := by unfold w₀ w₁; ring
  have hTri : ‖w₁-w₀‖ ≤ ‖z₁-z₀‖+t*‖m₁-m₀‖ := by
    rw [hW]
    simpa only [norm_mul,Complex.norm_of_nonneg ht] using
      norm_add_le (z₁-z₀) ((t : ℂ)*(m₁-m₀))
  have hs := h.trans (mul_le_mul_of_nonneg_left hTri hB)
  rw [mul_add,← mul_assoc, mul_comm B t] at hs
  have hAbsorb := mul_le_mul_of_nonneg_right hSmall (norm_nonneg (m₁-m₀))
  linarith only [hs,hAbsorb]

end LevyProbe
