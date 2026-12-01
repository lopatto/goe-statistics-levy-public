module

public import Gaussian.DeformedShiftPhysicalPrimitive
public import Gaussian.DeformedShiftT2PhaseFullArea
public import Gaussian.DeformedShiftT2ReferenceWick
public import Gaussian.DeformedShiftVarianceContourCentralArea

/-! The signed central comparison used to close the solved T2 area. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The central integral of the solved measured T2 covariance differs
from the reference Wick area by a power under the original clocks. -/
def LSYDeformedNativeSolvedT2AreaRate (A ω₀ ω₁ : ℝ) : Prop :=
  let εa := min (ω₁/120) ((ω₀/2-ω₁)/64)
  let ωℓ := ω₁+3*εa
  let α := εa/4
  let δ := ω₁/200
  let ρ := (semicircleDensity 0).toNNReal
  ∀ B > (1:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    let N := (n:ℝ)
    let M := ((2*n-1:ℕ):ℝ)
    let κ := N/M
    let t := N^(9*ω₁/5-1)
    let q := Real.toNNReal (M^(ω₁-1)/κ)
    let cutoff := Real.toNNReal (M^ωℓ/(N*(ρ:ℝ)))
    let r := M^(ω₁+α-1)/κ
    let R := N^(A+B+3)
    let f := deformedShiftGrowingRawHeatProfileTest q ρ cutoff r R
    let χ := scaledShiftCutoff R
    let η₀ := N^(4*δ-1)
    ∀ (u : UpperEntries n) (r₀ : ℝ), 0 < r₀ → r₀ ≤ 1 →
      N^(δ-1) ≤ η₀ → N^(2*δ)*η₀ < r₀ → RegularAt u 0 r₀ η₀ 10 B →
      N^δ*η₀ ≤ t → t ≤ N^(-δ)*r₀^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) → ∀ s : ℝ, |s| ≤ N^δ →
        let h := 1/(32*B^2)
        let D := deformedShiftVarianceContourCentralRegion (r₀/4) (N^(5*δ-1)) h
        let μ := gaussianFrom u t
        let ψ := charFun (μ.map (centeredShiftSpectralStatistic μ f)) s
        ‖(∫ p in D, helfferDbarTwice f χ p.1 p.2*
              deformedShiftT2SolvedFullArea u t f χ s ((p.1:ℂ)+(p.2:ℂ)*Complex.I)) -
          (Complex.I*(s:ℂ)/(2*(Real.pi:ℂ)))*
            deformedShiftVarianceContourAreaPair f f χ D D
              (fun z v => deformedShiftT2ReferenceWick u t z v ψ)‖ ≤ C*N^(-c)

end LevyProbe
