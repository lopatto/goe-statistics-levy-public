module

public import Gaussian.BrownianCellMaximum

/-! Whole-path measurable versions of independent Brownian coordinates. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyProbe

/-- A finite independent Brownian family has globally measurable continuous
versions that agree on one common full-probability event at every time. -/
theorem exists_measurable_independentBrownian_versions {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    (hInd : iIndepFun (fun i ω t => B i t ω) P) :
    ∃ W : ι → Ω → C(ℝ≥0,ℝ), (∀ i, Measurable (W i)) ∧
      (∀ i, IsBrownianReal (fun t ω => W i ω t) P) ∧
      iIndepFun (fun i ω t => W i ω t) P ∧
      ∀ᵐ ω ∂P, ∀ i t, W i ω t = B i t ω := by
  choose W hW hEq using fun i => exists_measurable_continuous_brownian_version (hB i)
  refine ⟨W,hW,?_,?_,ae_all_iff.2 hEq⟩
  · intro i
    exact ⟨(hB i).toIsPreBrownianReal.congr
      (fun t => (hEq i).mono fun ω h => (h t).symm),ae_of_all _ fun ω => (W i ω).continuous⟩
  · exact hInd.congr fun i => (hEq i).mono fun ω h => funext fun t => (h t).symm

end LevyProbe
