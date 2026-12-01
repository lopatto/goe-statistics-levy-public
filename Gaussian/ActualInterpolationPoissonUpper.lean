module

public import Gaussian.ActualInterpolationDensityIntegral
public import Gaussian.SpectralMeasurePoissonUpper
import Mathlib.MeasureTheory.Measure.Real

/-! The bounded inverse-label density controls the actual reference Poisson averages. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace LevyProbe

/-- On an atom-free interior set the physical pushforward integrates against
the exact inverse-label density. -/
theorem integral_interpolationBaseLabelMeasure_map_eq_inverseDensity
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo ≤ hi)
    {ψ transport : ℝ → ℝ} (hQ : Measurable transport)
    (hC : ContinuousOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hS : StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hSame : EqOn transport ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hD : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), HasDerivAt ψ (deriv ψ x) x)
    (hPos : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), 0 < deriv ψ x)
    {J : Set ℝ} (hJ : MeasurableSet J) (hWindow : J ⊆ Ioo (ψ lo) (ψ hi))
    (hOuter : ∀ i : Fin n, i ∉ Icc lo hi → transport i ∉ J)
    {f : ℝ → ℝ} (hf : Measurable f) :
    let hℝ : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h
    let q := classicalSpectralLocation (clampedCentralLabel (lo : ℝ) (hi : ℝ) hℝ ψ)
    let ρ := inverseTransportDensity (n : ℝ)⁻¹ (deriv ψ) q
    (∫ E in J, f E ∂((interpolationBaseLabelMeasure p lo hi).map transport)) =
      ∫ E in J, ρ E*f E := by
  intro hℝ q ρ
  have hIntegral := integral_interpolationBaseLabelMeasure_eq_inverseDensity hp₀ hp₁ h hQ hC hS
    hSame hD hPos hJ hWindow hOuter (fun _ => (1 : ℂ)) (fun E => (f E : ℂ))
  have hReal : (∫ x in transport ⁻¹' J, f (transport x) ∂(interpolationBaseLabelMeasure p lo hi)) =
      ∫ E in J, ρ E*f E := by
    apply Complex.ofReal_injective
    simpa only [one_mul,← Complex.ofReal_mul,integral_complex_ofReal,ρ,q] using hIntegral
  rw [setIntegral_map hJ hf.aestronglyMeasurable hQ.aemeasurable]
  exact hReal

/-- The actual physical reference has no atom at any energy in its
central continuous interval away from the exterior particles. -/
theorem interpolationBaseLabelMeasure_map_singleton_zero
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {ψ transport : ℝ → ℝ} (hQ : Measurable transport)
    (hC : ContinuousOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hS : StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hSame : EqOn transport ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hD : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), HasDerivAt ψ (deriv ψ x) x)
    (hPos : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), 0 < deriv ψ x)
    {E : ℝ} (hWindow : E ∈ Ioo (ψ lo) (ψ hi))
    (hOuter : ∀ i : Fin n, i ∉ Icc lo hi → transport i ≠ E) :
    ((interpolationBaseLabelMeasure p lo hi).map transport) {E} = 0 := by
  let μ := interpolationBaseLabelMeasure p lo hi
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationBaseLabelMeasure hp₀ hp₁ h
  let ν := μ.map transport
  let _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hQ MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hX := integral_interpolationBaseLabelMeasure_map_eq_inverseDensity hp₀ hp₁ h.le hQ hC hS
    hSame hD hPos (J := {E}) (measurableSet_singleton E)
      (singleton_subset_iff.mpr hWindow) (fun i hi => hOuter i hi)
      (f := fun _ => 1) measurable_const
  have hMass : ν.real {E} = 0 := by
    have hNull : volume {E} = 0 := measure_singleton E
    simp only [Measure.restrict_eq_zero.mpr hNull,integral_zero_measure,integral_const,
      Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_one] at hX
    exact hX
  exact (measureReal_eq_zero_iff (measure_ne_top ν _)).mp hMass

end LevyProbe
