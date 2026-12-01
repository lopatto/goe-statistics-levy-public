module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Basic.ENNReal.Inv

/-! Equality of probability measures with a shared unnormalized reference measure. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace LevyProbe

/-- Two probability measures proportional to the same measure coincide. -/
theorem probabilityMeasure_eq_of_smul_same {X : Type*} [MeasurableSpace X] {μ ν ρ : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a b : ℝ≥0∞}
    (hμ : μ = a • ρ) (hν : ν = b • ρ) : μ = ν := by
  have ha : a * ρ univ = 1 := by rw [← smul_eq_mul, ← smul_apply, ← hμ, measure_univ]
  have hb : b * ρ univ = 1 := by rw [← smul_eq_mul, ← smul_apply, ← hν, measure_univ]
  have hab := (ENNReal.eq_inv_of_mul_eq_one_left ha).trans (ENNReal.eq_inv_of_mul_eq_one_left hb).symm
  rw [hμ, hν, hab]

end LevyProbe
