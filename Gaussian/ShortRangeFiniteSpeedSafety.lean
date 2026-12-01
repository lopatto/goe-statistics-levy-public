module

public import Gaussian.ShortRangeAnchoredFiniteSpeed

/-! The finite set of good-event inequalities defines an adapted closed safety condition. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyProbe

/-- Finitely many continuous adapted inequalities may be stopped at their first
failure. This supplies exactly the time-section measurability and pathwise open
failure set used by the weighted finite-speed estimate. -/
theorem shortRange_finiteSpeed_safety_observed {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    [Countable κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (score : ℝ → κ → Ω → ℝ) (hMeas : ∀ (s : ℝ≥0) k, Measurable[ℱ s] (score s k))
    (hCont : ∀ᵐ w ∂P, ∀ k, Continuous (fun s => score s k w)) :
    let G (s : ℝ) : Set Ω := {w | ∀ k, score s k w ≤ 0}
    (∀ s : ℝ≥0, MeasurableSet[ℱ s] (G s)) ∧ (∀ᵐ w ∂P, IsOpen {s : ℝ | w ∉ G s}) := by
  intro G
  constructor
  · intro s
    have hEq : G s = ⋂ k, {w | score s k w ≤ 0} := by
      ext w
      simp [G]
    rw [hEq]
    exact MeasurableSet.iInter fun k => measurableSet_le (hMeas s k) measurable_const
  · filter_upwards [hCont] with w hw
    have hEq : {s : ℝ | w ∉ G s} = ⋃ k, {s : ℝ | 0 < score s k w} := by
      ext s
      simp [G,not_le]
    rw [hEq]
    exact isOpen_iUnion fun k => isOpen_lt continuous_const (hw k)

end LevyProbe
