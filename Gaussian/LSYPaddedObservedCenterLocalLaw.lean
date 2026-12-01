module

public import Gaussian.LSYPaddedObservedChart
public import Gaussian.CanonicalMixedBulkComplexTrace
public import Gaussian.SpectralVectorContinuity

/-! Retain the actual reference modulus and empirical trace at the selected center.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The positive-time physical branch and the A.7 trace on its full local
strip use the very same compact observed center and native chart. -/
structure LSYPaddedObservedCenterLocalLaw {n : ℕ} (μ : Measure ℝ) {T : ℝ}
    (Γ rates : C(Icc (0:ℝ) T,ℝ)) (Z : DysonWindowPath n T)
    (radius energyCap startup B Ctrace e : ℝ) : Prop where
  radius_le : radius ≤ energyCap
  position : ∀ t : Icc (0:ℝ) T, Γ t ∈ Ioo (-radius) radius
  rate : ∀ t : Icc (0:ℝ) T, 0 < t.val →
    rates t = (freeSpectralMeasureStieltjes μ t.val (Γ t:ℂ)).re
  complex_modulus : ∀ t : Icc (0:ℝ) T, 0 < t.val → ∀ z₀ z₁ : ℂ,
    z₀.re ∈ Ioo (-(2*radius)) (2*radius) → z₁.re ∈ Ioo (-(2*radius)) (2*radius) →
    0 ≤ z₀.im → 0 ≤ z₁.im →
    ‖freeSpectralMeasureStieltjes μ t.val z₁-freeSpectralMeasureStieltjes μ t.val z₀‖ ≤
      2*(B/startup)*‖z₁-z₀‖
  trace : ∀ t : Icc (0:ℝ) T, ∀ E ∈ Icc (-(2*radius)) (2*radius),
    ∀ η ∈ Icc ((n:ℝ)^(e-1)) 1,
      let z := (E:ℂ)+(η:ℂ)*Complex.I
      ‖stieltjesVector (Z t) z-freeSpectralMeasureStieltjes μ t.val z‖ ≤ Ctrace*(n:ℝ)^e/((n:ℝ)*η)

end LevyProbe
