module

public import Gaussian.DysonPaddedReferenceMeasure
public import Gaussian.DysonPaddedReferenceStieltjes

/-! Exact remote-pole perturbation of the actual padded endpoint reference. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- In native physical coordinates, the actual padded endpoint reference
has exactly its native transform plus the distant ghosts at weight (1/N). -/
theorem spectralMeasureStieltjes_dysonPaddedReference_eq {n : ℕ} {q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (center : Fin (n+1)) {lo hi : Fin (n+1)} (h : lo < hi)
    {f : ℝ → ℝ} (hF : Measurable f) (x : Fin (n+1) → ℝ) (outer gap E : ℝ) {z : ℂ} (hz : 0 < z.im) :
    let a := dysonPaddedEnergyScale n
    let c := ((n-center.val:ℕ):ℝ)
    let A (u : ℝ) := a*(u-E)
    let ψ (u : ℝ) := A (f (u-c))
    let y := dysonPaddedCenteredInput center outer gap E x
    let μ := interpolationReferenceMeasure q lo hi f x
    let ν := interpolationReferenceMeasure q (dysonPaddedRank center lo) (dysonPaddedRank center hi) ψ y
    spectralMeasureStieltjes ν ((a:ℂ)*(z-(E:ℂ))) = spectralMeasureStieltjes μ z+
      (((n+1:ℕ):ℂ))⁻¹*∑ j : Fin n,
        spectralCauchyKernel z (dysonPaddedStart center outer gap x (dysonPaddedGhostRank center j)) := by
  intro a c A ψ y μ ν
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationReferenceMeasure hq₀ hq₁ h hF x
  have hMap := interpolationReferenceMeasure_dysonPadded_eq hq₀ hq₁ center h.le hF x outer gap E
  change ν = _ at hMap
  rw [hMap]
  exact spectralMeasureStieltjes_padded_compression_eq μ
    (fun j => dysonPaddedStart center outer gap x (dysonPaddedGhostRank center j)) E hz

end LevyProbe
