module

public import Gaussian.AffineInterpolationCenter

/-! A single deterministic support cap covers both pieces of the actual starting reference. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- Compact central chart and exterior particle bounds give an exact
almost-sure bound under the normalized starting spectral measure. -/
theorem ae_abs_le_interpolationReferenceMeasure
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo ≤ hi)
    {ψ : ℝ → ℝ} (hMeas : Measurable ψ) (v : Fin n → ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hψ : ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), |ψ x| ≤ R)
    (hv : ∀ i, |v i| ≤ R) :
    ∀ᵐ x ∂(interpolationReferenceMeasure p lo hi ψ v), |x| ≤ R := by
  rw [← map_interpolationBaseLabelMeasure hp₀ hp₁ h hMeas v]
  let φ := interpolationExtendedPath lo hi ψ v
  have hφ : Measurable φ := measurable_interpolationExtendedPath lo hi hMeas v
  have hS : MeasurableSet {x : ℝ | |x| ≤ R} := measurableSet_le (continuous_id : Continuous (fun x : ℝ => x)).abs.measurable measurable_const
  exact (ae_map_iff hφ.aemeasurable hS).2
    (ae_of_all _ (abs_interpolationExtendedPath_le lo hi ψ v hR hψ hv))

end LevyProbe
