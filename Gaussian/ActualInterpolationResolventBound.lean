module

public import Gaussian.ActualInterpolationDensityIntegral
public import Gaussian.WeightedResolventCore
public import Gaussian.SecondDerivativeTaylorBound

/-! The height-uniform second resolvent moment of the actual normalized reference. -/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory

namespace LevyProbe

/-- On an atom-free central interval the exact inverse-label density gives
the source-scale second-resolvent bound, including with the displacement weight. -/
theorem norm_interpolationBaseLabelMeasure_weightedSquaredResolvent_le
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo ≤ hi)
    {ψ transport weight : ℝ → ℝ} (hTransport : Measurable transport) (hWeight : Measurable weight)
    (hC : ContinuousOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hS : StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hSame : EqOn transport ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hD : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), HasDerivAt ψ (deriv ψ x) x)
    (hPos : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), 0 < deriv ψ x)
    {w : ℂ} (hw : 0 < w.im) {r D C U : ℝ} (hr : 0 < r) (hD₀ : 0 ≤ D) (hC₀ : 0 ≤ C)
    (hWindow : Icc (w.re-r) (w.re+r) ⊆ Ioo (ψ lo) (ψ hi))
    (hOuter : ∀ i : Fin n, i ∉ Icc lo hi → transport i ∉ Icc (w.re-r) (w.re+r))
    (hW : ∀ᵐ x ∂(interpolationBaseLabelMeasure p lo hi), |weight x| ≤ D)
    (hAnchor : (spectralMeasureStieltjes ((interpolationBaseLabelMeasure p lo hi).map transport)
      ⟨w.re,r⟩).im ≤ U) :
    let hℝ : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h
    let q := classicalSpectralLocation (clampedCentralLabel (lo : ℝ) (hi : ℝ) hℝ ψ)
    let g := fun E => inverseTransportDensity (n : ℝ)⁻¹ (deriv ψ) q E*weight (q E)
    (∀ E ∈ Icc (w.re-r) (w.re+r), DifferentiableAt ℝ g E ∧
      DifferentiableAt ℝ (deriv g) E ∧ |g E| ≤ C ∧
      |deriv g E| ≤ C/r ∧ |deriv (deriv g) E| ≤ C/r^2) →
    ‖∫ x, (weight x : ℂ)*(spectralCauchyKernel w (transport x))^2
      ∂(interpolationBaseLabelMeasure p lo hi)‖ ≤ (C*(Real.pi+6)+2*D*U)/r := by
  intro hℝ q g hG
  let μ := interpolationBaseLabelMeasure p lo hi
  have hlt : lo < hi := by
    by_contra! he
    have he' : lo = hi := le_antisymm h he
    have hWre := hWindow (show w.re ∈ Icc (w.re-r) (w.re+r) from
      ⟨by linarith only [hr],by linarith only [hr]⟩)
    rw [he'] at hWre
    exact (lt_irrefl _ (hWre.1.trans hWre.2))
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationBaseLabelMeasure hp₀ hp₁ hlt
  let J := Icc (w.re-r) (w.re+r)
  have hwIn : w.re ∈ J := ⟨by linarith only [hr],by linarith only [hr]⟩
  have he₀ : affineSpectralPosition transport weight 0 = transport := by
    funext x
    simp only [affineSpectralPosition,zero_mul,add_zero]
  have hCore := integral_interpolationBaseLabelMeasure_eq_inverseDensity hp₀ hp₁ h hTransport hC hS
    hSame hD hPos (J := J) measurableSet_Icc hWindow hOuter
    (fun x => (weight x : ℂ)) (fun E => (spectralCauchyKernel w E)^2)
  have hJ : w.re-r ≤ w.re+r := by linarith only [hr]
  have hCore' :
      (∫ x in affineSpectralPosition transport weight 0 ⁻¹' J,
        (weight x : ℂ)*(affineSpectralKernel transport weight 0 w x)^2 ∂μ) =
      ∫ E in w.re-r..w.re+r, (g E : ℂ)*(spectralCauchyKernel w E)^2 := by
    simp only [affineSpectralKernel,he₀]
    rw [hCore,intervalIntegral.integral_of_le hJ,← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro E _
    simp only [g,q,Complex.ofReal_mul,mul_assoc]
  have hCont : ContinuousOn (fun E => (g E : ℂ)) J :=
    Complex.continuous_ofReal.comp_continuousOn
      (fun E hE => (hG E hE).1.continuousAt.continuousWithinAt)
  have hTaylor (E : ℝ) (hE : E ∈ J) :
      ‖(g E : ℂ)-(g w.re : ℂ)-((deriv g w.re : ℝ) : ℂ)*((E-w.re : ℝ):ℂ)‖ ≤
        (C/r^2)*|E-w.re|^2 := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_sub,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact abs_sub_linear_le_mul_sq_of_second_derivative hwIn hE (by positivity)
      (fun e he => (hG e he).1.hasDerivAt) (fun e he => (hG e he).2.1.hasDerivAt)
      (fun e he => (hG e he).2.2.2.2)
  have h₂ := norm_integral_weighted_affineSpectralKernel_sq_le_inv_radius μ hTransport hWeight
    hD₀ hW 0 hw hr hC₀ (fun E => (g E : ℂ)) (g w.re : ℂ) ((deriv g w.re : ℝ) : ℂ) hCont
    (by simpa only [Complex.norm_real,Real.norm_eq_abs] using (hG w.re hwIn).2.2.1)
    (by simpa only [Complex.norm_real,Real.norm_eq_abs] using (hG w.re hwIn).2.2.2.1)
    hTaylor (by simpa only [he₀] using hAnchor) hCore'
  simpa only [affineSpectralKernel,he₀] using h₂

end LevyProbe
