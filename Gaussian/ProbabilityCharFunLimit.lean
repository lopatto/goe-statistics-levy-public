module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Existence of a probability law with a prescribed characteristic-function limit. -/

@[expose] public section

open Filter MeasureTheory Set BoundedContinuousFunction
open scoped Topology

namespace LevyProbe

/-- `universalityperturbation2`: the existence direction of the real
characteristic-function limit criterion. Tightness supplies a weak cluster
point, whose characteristic function is the original pointwise limit. -/
theorem exists_probabilityMeasure_of_charFun_limit
    {μ : ℕ → ProbabilityMeasure ℝ} {φ : ℝ → ℂ} (hContinuous : ContinuousAt φ 0)
    (hφ : ∀ t, Tendsto (fun n => charFun (μ n) t) atTop (𝓝 (φ t))) :
    ∃ ν : ProbabilityMeasure ℝ, ∀ t, charFun ν t = φ t := by
  have hTight : IsTightMeasureSet (range fun n => (μ n : Measure ℝ)) :=
    isTightMeasureSet_of_tendsto_charFun hContinuous hφ
  have hSet : {((p : ProbabilityMeasure ℝ) : Measure ℝ) | p ∈ range μ} =
      range (fun n => (μ n : Measure ℝ)) := by
    ext p
    constructor
    · rintro ⟨q, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨μ n, mem_range_self n, rfl⟩
  have hCompact : IsCompact (closure (range μ)) :=
    isCompact_closure_of_isTightMeasureSet (hSet.symm ▸ hTight)
  let F := Ultrafilter.of (atTop : Filter ℕ)
  have hMap : (F.map μ : Filter (ProbabilityMeasure ℝ)) ≤ 𝓟 (closure (range μ)) := by
    change Filter.map μ (F : Filter ℕ) ≤ _
    exact tendsto_principal.mpr (Eventually.of_forall fun n => subset_closure (mem_range_self n))
  obtain ⟨ν, -, hLimit⟩ := hCompact.ultrafilter_le_nhds (F.map μ) hMap
  have hν : Tendsto μ (F : Filter ℕ) (𝓝 ν) := hLimit
  refine ⟨ν, fun t => ?_⟩
  have hLimitT : Tendsto (fun n => charFun (μ n) t) (F : Filter ℕ) (𝓝 (charFun ν t)) :=
    by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at hν
      simpa only [charFun_eq_integral_innerProbChar] using hν (innerProbChar t)
  have hφT : Tendsto (fun n => charFun (μ n) t) (F : Filter ℕ) (𝓝 (φ t)) :=
    (hφ t).mono_left (Ultrafilter.of_le atTop)
  exact tendsto_nhds_unique hLimitT hφT

end LevyProbe
