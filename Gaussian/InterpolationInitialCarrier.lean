module

public import Gaussian.InterpolationInitialDeformedData
public import Gaussian.InterpolationInitialGOEData
public import Mathlib.Probability.HasLaw

/-! The Borel starting events transfer to the exact carrier used by the coupled interpolation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- Marginal laws suffice to transfer the two Borel starting sets to the
common probability carrier, where the two comparisons hold simultaneously. -/
theorem measureReal_joint_start_failure_le_of_hasLaw
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure X} {ν : Measure Y}
    {x : Ω → X} {y : Ω → Y} (hx : HasLaw x μ P) (hy : HasLaw y ν P)
    {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.real {ω | ¬ (x ω ∈ A ∧ y ω ∈ B)} ≤ μ.real Aᶜ+ν.real Bᶜ := by
  have hX : P.real {ω | x ω ∉ A} = μ.real Aᶜ := by
    change (P {ω | x ω ∈ Aᶜ}).toReal = (μ Aᶜ).toReal
    exact congrArg ENNReal.toReal (hx.measure_eq (p := fun v => v ∈ Aᶜ) hA.compl)
  have hY : P.real {ω | y ω ∉ B} = ν.real Bᶜ := by
    change (P {ω | y ω ∈ Bᶜ}).toReal = (ν Bᶜ).toReal
    exact congrArg ENNReal.toReal (hy.measure_eq (p := fun v => v ∈ Bᶜ) hB.compl)
  have he : {ω | ¬ (x ω ∈ A ∧ y ω ∈ B)} = {ω | x ω ∉ A} ∪ {ω | y ω ∉ B} := by
    ext ω
    exact not_and_or
  rw [he,← hX,← hY]
  exact measureReal_union_le _ _

end LevyProbe
