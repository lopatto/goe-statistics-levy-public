module

public import Gaussian.ActualInterpolationPoissonUpper
public import Gaussian.ActualReferencePoissonLower
public import Gaussian.PoissonHeightComparisons

/-! The bounded core and broad center anchors control all interpolation heights. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The center-height anchors bound all shifted heights above radius `r`. -/
theorem im_spectralMeasureStieltjes_le_of_centerAnchors
    (μ : Measure ℝ) [IsFiniteMeasure μ] {w : ℂ} {r G U : ℝ}
    (hr : 0 < r) (hrG : r ≤ G) (hw : r ≤ w.im) (hRe : |w.re| ≤ G) (hU : 0 ≤ U)
    (hAnchor : ∀ η ≥ G, (spectralMeasureStieltjes μ ⟨0,η⟩).im ≤ U) :
    (spectralMeasureStieltjes μ w).im ≤ (3*G/r)*U := by
  have hG : 0 < G := hr.trans_le hrG
  have hy : 0 < w.im := hr.trans_le hw
  have hShift (η : ℝ) (hη : G ≤ η) : (spectralMeasureStieltjes μ ⟨w.re,η⟩).im ≤ 3*U := by
    have h := im_spectralMeasureStieltjes_le_three_at_shift μ (hG.trans_le hη)
      (E := w.re) (A := 0) (by simpa only [sub_zero] using hRe.trans hη)
    exact h.trans (mul_le_mul_of_nonneg_left (hAnchor η hη) (by norm_num))
  by_cases hLarge : G ≤ w.im
  · have h := hShift w.im hLarge
    have hBound : 3 ≤ 3*G/r := (le_div_iff₀ hr).2 (by linarith only [hrG])
    exact h.trans (mul_le_mul_of_nonneg_right hBound hU)
  · have hLess : w.im ≤ G := le_of_not_ge hLarge
    have h := im_spectralMeasureStieltjes_le_height_ratio μ hy hLess w.re
    apply h.trans
    calc
      _ ≤ (G/w.im)*(3*U) := mul_le_mul_of_nonneg_left (hShift G le_rfl) (by positivity)
      _ ≤ (G/r)*(3*U) := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hG.le hr hw) (by positivity)
      _ = _ := by ring

/-- The exact normalized interpolation reference has a uniform imaginary
bound at every height in its shifted, atom-free central corridor. -/
theorem im_interpolationReferenceStieltjes_le_of_bounded_core
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {ψ : ℝ → ℝ} (hPath : Measurable ψ) (x : Fin n → ℝ)
    (hC : ContinuousOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hS : StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hD : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), HasDerivAt ψ (deriv ψ x) x)
    (hPos : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), 0 < deriv ψ x)
    {w : ℂ} (hw : 0 < w.im) {r G U C : ℝ} (hr : 0 < r) (hrG : r ≤ G) (hRe : |w.re| ≤ G)
    (hU : 0 ≤ U) (hC₀ : 0 ≤ C)
    (hWindow : Icc (w.re-r) (w.re+r) ⊆ Ioo (ψ lo) (ψ hi))
    (hOuter : ∀ i : Fin n, i ∉ Icc lo hi → interpolationExtendedPath lo hi ψ x i ∉ Icc (w.re-r) (w.re+r)) :
    let μ := interpolationReferenceMeasure p lo hi ψ x
    let hℝ : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h.le
    let q := classicalSpectralLocation (clampedCentralLabel (lo : ℝ) (hi : ℝ) hℝ ψ)
    let ρ := inverseTransportDensity (n : ℝ)⁻¹ (deriv ψ) q
    ContinuousOn ρ (Icc (w.re-r) (w.re+r)) →
    (∀ E ∈ Icc (w.re-r) (w.re+r), ρ E ≤ C) →
    (∀ η ≥ G, (spectralMeasureStieltjes μ ⟨0,η⟩).im ≤ U) →
    (spectralMeasureStieltjes μ w).im ≤ C*Real.pi+2*((3*G/r)*U) := by
  intro μ hℝ q ρ hρ hB hAnchor
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h hPath x
  let transport := interpolationExtendedPath lo hi ψ x
  let J := Icc (w.re-r) (w.re+r)
  have hRef : (interpolationBaseLabelMeasure p lo hi).map transport = μ :=
    map_interpolationBaseLabelMeasure hp₀ hp₁ h.le hPath x
  have hG : 0 < G := hr.trans_le hrG
  have hU₀ : 0 ≤ (3*G/r)*U := by positivity
  by_cases hHigh : r ≤ w.im
  · exact (im_spectralMeasureStieltjes_le_of_centerAnchors μ hr hrG hHigh hRe hU hAnchor).trans
      (by linarith only [mul_nonneg hC₀ Real.pi_pos.le,hU₀])
  have hR : (spectralMeasureStieltjes μ ⟨w.re,r⟩).im ≤ (3*G/r)*U :=
    im_spectralMeasureStieltjes_le_of_centerAnchors μ hr hrG le_rfl hRe hU hAnchor
  have hCore := integral_interpolationBaseLabelMeasure_map_eq_inverseDensity hp₀ hp₁ h.le
    (measurable_interpolationExtendedPath lo hi hPath x) hC hS
    (fun _ hx => interpolationExtendedPath_of_mem ψ x hx) hD hPos
    (J := J) measurableSet_Icc hWindow hOuter
    ((Complex.continuous_im.comp (continuous_spectralCauchyKernel hw)).measurable)
  change (∫ E in J, (spectralCauchyKernel w E).im ∂((interpolationBaseLabelMeasure p lo hi).map transport)) =
    ∫ E in J, ρ E*(spectralCauchyKernel w E).im at hCore
  rw [hRef] at hCore
  exact im_spectralMeasureStieltjes_le_of_density_core μ hw hr (le_of_not_ge hHigh) hC₀ ρ hρ hB hCore hR

end LevyProbe
