module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrating a bound on a measurable good event. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- A good-event bound and a global bound control the expectation under a
probability law. The error term is proportional to the bad-event probability. -/
theorem norm_integral_le_good_bad {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {bad : Set α} (hbad : MeasurableSet bad)
    {B A : ℝ} (hB : 0 ≤ B) (hgood : ∀ x ∉ bad, ‖f x‖ ≤ B) (hall : ∀ x, ‖f x‖ ≤ A) :
    ‖∫ x, f x ∂μ‖ ≤ B + A * (μ bad).toReal := by
  classical
  let g : α → ℝ := bad.indicator (fun _ => A)
  have hg : Integrable g μ := (integrable_const A).indicator hbad
  calc
    _ ≤ ∫ x, B + g x ∂μ := by
      refine norm_integral_le_of_norm_le ((integrable_const B).add hg) (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ bad
      · simpa [g, indicator_of_mem hx] using
          ((hall x).trans (show A ≤ B + A from le_add_of_nonneg_left hB))
      · simpa [g, indicator_of_notMem hx] using hgood x hx
    _ = _ := by
      rw [integral_add (integrable_const B) hg, integral_const]
      unfold g
      simp [integral_indicator_const, hbad, measureReal_def, mul_comm]

end LevyProbe
