module

public import Gaussian.ShortRangeLabelFTC

/-! Coordinate label identities assemble into a Bochner integral in the uniform path norm. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace LevyProbe

/-- The coordinate FTC of a bounded measurable path variation gives an exact
identity for the Bochner integral of the whole compact path. -/
theorem intervalIntegral_shortRangePathDerivative_eq
    {ι K : Type*} [Fintype ι] [MetricSpace K] [CompactSpace K]
    {D : ℝ → C(K,ι → ℝ)} (hD : Measurable D) {M : ℝ}
    (hBound : ∀ᵐ a : ℝ ∂volume.restrict (uIoc (0:ℝ) 1), ‖D a‖ ≤ M)
    {v : C(K,ι → ℝ)}
    (hFTC : ∀ t i, ∫ a in (0:ℝ)..1, D a t i = v t i) :
    IntervalIntegrable D volume 0 1 ∧ (∫ a in (0:ℝ)..1, D a) = v := by
  let ν := volume.restrict (uIoc (0:ℝ) 1)
  let _ : IsFiniteMeasure ν := ⟨by
    change (volume.restrict (uIoc (0:ℝ) 1)) Set.univ < ⊤
    rw [Measure.restrict_apply_univ,uIoc_of_le (zero_le_one : (0:ℝ) ≤ 1),Real.volume_Ioc]
    simp⟩
  have hI : IntervalIntegrable D volume 0 1 := intervalIntegrable_iff.2
    (Integrable.of_bound hD.stronglyMeasurable.aestronglyMeasurable M hBound)
  refine ⟨hI,?_⟩
  apply ContinuousMap.ext
  intro t
  funext i
  let E : C(K,ι → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R:=ℝ) i).comp (ContinuousMap.evalCLM ℝ t)
  change E (∫ a in (0:ℝ)..1, D a) = E v
  rw [← E.intervalIntegral_comp_comm hI]
  exact hFTC t i

end LevyProbe
