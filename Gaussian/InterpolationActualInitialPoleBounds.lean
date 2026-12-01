module

public import Gaussian.InterpolationInitialGeometry
public import Gaussian.InterpolationReferencePoissonBounds
public import Gaussian.ActualInterpolationResolventBound
public import Gaussian.CentralLabelDensityProfile

/-! The exact initial mixed density and exterior separation give the physical pole bounds. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The original rank-curve derivatives give the uniform Poisson floor
and ceiling and the height-uniform `1/t₀` squared-pole bound on the whole
interpolation corridor, including arbitrarily small positive heights. -/
theorem interpolationReference_initial_pole_bounds
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {ψ : ℝ → ℝ} (hψM : Measurable ψ) (x : Fin n → ℝ)
    (hCont : ContinuousOn ψ (Icc (lo : ℝ) (hi : ℝ))) (hStrict : StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    {t₀ r q g G b e c C B₁ B₂ U V : ℝ} (ht₀ : 0 < t₀) (htR : t₀ ≤ r) (hrG : r ≤ G)
    (hc : 0 < c) (hC : 0 < C) (hU : 0 ≤ U) (hV : 0 < V)
    (hq : q ≤ 1) (hb : 0 ≤ b) (hMargin : b+e+r < (1-q)*g)
    (hEnds₀ : ψ lo ≤ -g) (hEnds₁ : g ≤ ψ hi) (hWidth₀ : -G ≤ ψ lo) (hWidth₁ : ψ hi ≤ G)
    (hLower : ∀ i < lo, x i ≤ ψ lo+b) (hUpper : ∀ i > hi, ψ hi-b ≤ x i)
    (hLip : ∀ u ∈ Icc (lo : ℝ) (hi : ℝ), ∀ v ∈ Icc (lo : ℝ) (hi : ℝ),
      |ψ u-ψ v| ≤ (C/(n : ℝ))*|u-v|)
    (hDer : ∀ u ∈ Ioo (lo : ℝ) (hi : ℝ), DifferentiableAt ℝ ψ u ∧
      DifferentiableAt ℝ (deriv ψ) u ∧ DifferentiableAt ℝ (deriv (deriv ψ)) u ∧
      deriv ψ u ∈ Icc (c/(n : ℝ)) (C/(n : ℝ)) ∧
      |deriv (deriv ψ) u| ≤ B₁/((n : ℝ)^2*t₀) ∧
      |deriv (deriv (deriv ψ)) u| ≤ B₂/((n : ℝ)^3*t₀^2)) :
    let μ := interpolationReferenceMeasure p lo hi ψ x
    let A := max 0 (max (1/c) (max (B₁/c^3) ((3*B₁^2+C*B₂)/c^5)))
    let U₀ := (1/c)*Real.pi+2*((3*G/r)*U)
    (∀ η ≥ G, (spectralMeasureStieltjes μ ⟨0,η⟩).im ≤ U) →
    ∀ E ∈ Icc (q*ψ lo) (q*ψ hi), ∀ w : ℂ, 0 < w.im → |w.re-E| ≤ e →
      (spectralMeasureStieltjes μ w).im ≤ U₀ ∧
      ‖∫ y, (spectralCauchyKernel w y)^2 ∂μ‖ ≤ (A*(Real.pi+6)+2*U₀)/t₀ ∧
      (∀ y ∈ Ioc (0 : ℝ) r, (2/C)*y ≤ μ.real (Icc (w.re-y) (w.re+y))) ∧
      (∀ H : ℝ, w.im ≤ H → (∀ η ∈ Icc G H, V ≤ (spectralMeasureStieltjes μ ⟨0,η⟩).im) →
        min ((2/C)*r/(2*G)) (V/3) ≤ (spectralMeasureStieltjes μ w).im) := by
  intro μ A U₀ hCenters E hE w hw hShift
  have hr : 0 < r := ht₀.trans_le htR
  have hG : 0 < G := hr.trans_le hrG
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt lo.isLt)
  have hℝ : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h.le
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h hψM x
  let transport := interpolationExtendedPath lo hi ψ x
  let J := Icc (w.re-r) (w.re+r)
  let J₀ := Icc (w.re-t₀) (w.re+t₀)
  obtain ⟨hCore,hOutside⟩ := interpolationReference_shiftedCore_inside hq hEnds₀ hEnds₁ hE hShift
    hMargin hb hLower hUpper
  have hSub : J₀ ⊆ J := Icc_subset_Icc (by linarith only [htR]) (by linarith only [htR])
  have hwJ : w.re ∈ J := ⟨by linarith only [hr],by linarith only [hr]⟩
  have hwRe : |w.re| ≤ G := abs_le.mpr
    ⟨hWidth₀.trans (hCore hwJ).1.le,(hCore hwJ).2.le.trans hWidth₁⟩
  have hD (y : ℝ) (hy : y ∈ Ioo (lo : ℝ) (hi : ℝ)) : HasDerivAt ψ (deriv ψ y) y :=
    (hDer y hy).1.hasDerivAt
  have hPos (y : ℝ) (hy : y ∈ Ioo (lo : ℝ) (hi : ℝ)) : 0 < deriv ψ y :=
    (div_pos hc hN).trans_le (hDer y hy).2.2.2.1.1
  let inv := classicalSpectralLocation (clampedCentralLabel (lo : ℝ) (hi : ℝ) hℝ ψ)
  let ρ := inverseTransportDensity (n : ℝ)⁻¹ (deriv ψ) inv
  have hProfile := centralLabelDensity_derivative_bounds hℝ hCont hStrict hN ht₀ hc hDer
  have hCρ : ContinuousOn ρ J := fun y hy => (hProfile y (hCore hy)).2.1.continuousAt.continuousWithinAt
  have hUpρ (y : ℝ) (hy : y ∈ J) : ρ y ≤ 1/c := (hProfile y (hCore hy)).1.2
  have hUpperZ (z : ℂ) (hz : 0 < z.im) (hre : z.re = w.re) :
      (spectralMeasureStieltjes μ z).im ≤ U₀ := by
    have hJ : Icc (z.re-r) (z.re+r) = J := by rw [hre]
    have hRef := im_interpolationReferenceStieltjes_le_of_bounded_core hp₀ hp₁ h hψM x
      hCont hStrict hD hPos hz hr hrG (by rwa [hre]) hU (by positivity : 0 ≤ 1/c)
      (by rwa [hJ]) (by rw [hJ]; exact hOutside)
    exact hRef (by rw [hJ]; exact hCρ) (by rw [hJ]; exact hUpρ) hCenters
  have hAt := hUpperZ w hw rfl
  have hA₀ : 0 ≤ A := le_max_left _ _
  have hAρ : 1/c ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA₁ : B₁/c^3 ≤ A := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hA₂ : (3*B₁^2+C*B₂)/c^5 ≤ A := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMap : (interpolationBaseLabelMeasure p lo hi).map transport = μ :=
    map_interpolationBaseLabelMeasure hp₀ hp₁ h.le hψM x
  have hCoreAnchor := hUpperZ (⟨w.re,t₀⟩ : ℂ) ht₀ rfl
  have hSquared := norm_interpolationBaseLabelMeasure_weightedSquaredResolvent_le hp₀ hp₁ h.le
    (measurable_interpolationExtendedPath lo hi hψM x) (weight := fun _ : ℝ => 1) measurable_const
    hCont hStrict (fun _ hy => interpolationExtendedPath_of_mem ψ x hy) hD hPos hw ht₀
    (D := 1) (U := U₀) zero_le_one hA₀ (hSub.trans hCore) (fun i hi' hiJ => hOutside i hi' (hSub hiJ))
    (ae_of_all _ fun _ => by norm_num) (by
      change (spectralMeasureStieltjes ((interpolationBaseLabelMeasure p lo hi).map transport) ⟨w.re,t₀⟩).im ≤ U₀
      rw [hMap]
      exact hCoreAnchor)
  have hReg (y : ℝ) (hy : y ∈ J₀) : DifferentiableAt ℝ ρ y ∧ DifferentiableAt ℝ (deriv ρ) y ∧
      |ρ y| ≤ A ∧ |deriv ρ y| ≤ A/t₀ ∧ |deriv (deriv ρ) y| ≤ A/t₀^2 := by
    obtain ⟨hB,hD₁,hD₂,h₁,h₂⟩ := hProfile y (hCore (hSub hy))
    refine ⟨hD₁,hD₂,?_,?_,?_⟩
    · rw [abs_of_nonneg ((by positivity : 0 ≤ 1/C).trans hB.1)]
      exact hB.2.trans hAρ
    · exact h₁.trans ((show B₁/(c^3*t₀) = (B₁/c^3)/t₀ by ring).le.trans
        (div_le_div_of_nonneg_right hA₁ ht₀.le))
    · exact h₂.trans ((show (3*B₁^2+C*B₂)/(c^5*t₀^2) = ((3*B₁^2+C*B₂)/c^5)/t₀^2 by ring).le.trans
        (div_le_div_of_nonneg_right hA₂ (sq_nonneg _)))
  have hS := hSquared (by simpa only [inv,ρ,mul_one] using hReg)
  have hIntegral : (∫ y, (spectralCauchyKernel w y)^2 ∂μ) =
      ∫ u, (spectralCauchyKernel w (transport u))^2 ∂(interpolationBaseLabelMeasure p lo hi) := by
    rw [← hMap,integral_map (measurable_interpolationExtendedPath lo hi hψM x).aemeasurable]
    exact ((continuous_spectralCauchyKernel hw).pow 2).aestronglyMeasurable
  have hSquare : ‖∫ y, (spectralCauchyKernel w y)^2 ∂μ‖ ≤ (A*(Real.pi+6)+2*U₀)/t₀ := by
    rw [hIntegral]
    simpa only [transport,Complex.ofReal_one,one_mul,mul_one] using hS
  have hMass (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) r) : (2/C)*y ≤ μ.real (Icc (w.re-y) (w.re+y)) := by
    have hBall : Icc (w.re-y) (w.re+y) ⊆ J :=
      Icc_subset_Icc (by linarith only [hy.2]) (by linarith only [hy.2])
    have hL := hCore (hBall (left_mem_Icc.mpr (by linarith only [hy.1])))
    have hR := hCore (hBall (right_mem_Icc.mpr (by linarith only [hy.1])))
    have hM := interpolationReferenceMeasure_real_ball_ge hp₀ hp₁ h hψM hCont hStrict x
      (div_pos hC hN) hLip hy.1.le hL.1.le hR.2.le
    simpa only [show (n : ℝ)*(C/(n : ℝ)) = C by field_simp [hN.ne']] using hM
  exact ⟨hAt,hSquare,hMass,fun H hH hAnchor =>
    min_le_im_spectralMeasureStieltjes_of_mass_and_anchors μ hw hr hrG hH hwRe (by positivity) hMass hAnchor⟩

end LevyProbe
