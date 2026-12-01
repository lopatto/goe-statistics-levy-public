module

public import Gaussian.FactorialCouplingBand
public import Gaussian.GOEConditioning

/-! The unfolded factorial expectation on a common probability carrier. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- `correlation`: pull an unfolded factorial test back to a matrix realization.
The relabeling may vary with the sample because the complete sum is invariant pointwise. -/
theorem factorialTest_map_eq_integral_relabelled {n k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → UpperEntries n} (hX : AEMeasurable X μ) (σ : Ω → Fin n ≃ Fin n)
    (E ρ : ℝ) {F : (Fin k → ℝ) → ℝ} (hF : Measurable F)
    {B : ℝ} (hB : ∀ v, ‖F v‖ ≤ B) :
    factorialTest (μ.map X) E ρ F =
      ∫ ω, ∑ ι : Fin k ↪ Fin n,
        F (fun i => (n : ℝ)*ρ*(eigenvalue (X ω) (σ ω (ι i))-E)) ∂μ := by
  rw [factorialTest_eq_integral_factorialSum (μ.map X) E ρ hF hB,
    integral_map hX (integrable_factorialSum (μ.map X) E ρ hF hB).aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ fun ω =>
    (sum_orderedFactorialSum_relabel (σ ω) (fun j => (n : ℝ)*ρ*(eigenvalue (X ω) j-E)) F).symm

end LevyProbe
