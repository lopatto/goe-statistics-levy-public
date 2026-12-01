module

public import Gaussian.DysonWindowClosedExit
public import Gaussian.DysonRankMeasurableDriver

/-! The closed pre-exit guard is measurable in the observed path prefix. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace LevyProbe

/-- The event that the first exit has not occurred strictly before the observation time
is measurable from the observed prefix, including for an exit at the current time. -/
theorem measurableSet_le_dysonWindowFirstHit_of_adapted_prefix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {T : ℝ≥0} {A : Set (Fin n → ℝ)} (hA : IsClosed A)
    (X : Ω → DysonWindowPath n T)
    (hX : ∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (X w))) (r : ℝ≥0) :
    MeasurableSet[ℱ r] {w | (r:ℝ) ≤ dysonWindowFirstHit (NNReal.coe_nonneg T) A (X w)} := by
  by_cases hr : r ≤ T
  · let h : (r:ℝ) ≤ T := by exact_mod_cast hr
    have hMeas : Measurable[ℱ r] (fun w => dysonWindowFirstHit (NNReal.coe_nonneg r) A
        (restrictDysonWindowPath h (X w))) :=
      (measurable_dysonWindowFirstHit (NNReal.coe_nonneg r) hA).comp (hX r hr)
    have hEq : {w | (r:ℝ) ≤ dysonWindowFirstHit (NNReal.coe_nonneg T) A (X w)} =
        {w | dysonWindowFirstHit (NNReal.coe_nonneg r) A (restrictDysonWindowPath h (X w)) = (r:ℝ)} := by
      ext w
      change (r:ℝ) ≤ dysonWindowFirstHit (NNReal.coe_nonneg T) A (X w) ↔
        dysonWindowFirstHit (NNReal.coe_nonneg r) A (restrictDysonWindowPath h (X w)) = (r:ℝ)
      rw [dysonWindowFirstHit_restrict (NNReal.coe_nonneg r) h hA (X w)]
      exact min_eq_left_iff.symm
    rw [hEq]
    let _ : MeasurableSpace Ω := ℱ r
    exact measurableSet_eq_fun hMeas measurable_const
  · have hEq : {w | (r:ℝ) ≤ dysonWindowFirstHit (NNReal.coe_nonneg T) A (X w)} = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro w hw
      have hUpper := (dysonWindowFirstHit_mem_Icc (NNReal.coe_nonneg T) hA (X w)).2
      exact hr (NNReal.coe_le_coe.mp ((show (r:ℝ) ≤ dysonWindowFirstHit (NNReal.coe_nonneg T) A (X w)
        from hw).trans hUpper))
    rw [hEq]
    exact @MeasurableSet.empty Ω (ℱ r)

end LevyProbe
