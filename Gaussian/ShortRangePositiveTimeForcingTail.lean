module

public import Gaussian.ShortRangeDuhamelPositiveTime
public import Gaussian.ShortRangeForcingTail

/-! The exterior force only contributes through the transition mass from exterior ranks. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix Interval

namespace LevyProbe

/-- The exterior Duhamel bound starts at zero even when the force is only
integrable there. The estimate needs its support and bound at positive times. -/
theorem ShortRangeKernelOn.abs_sub_evolution_le_of_positiveTime_forcing_tail
    {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ℝ → ι → ι → ℝ} {T : ℝ}
    {U : ℝ → ℝ → Matrix ι ι ℝ} (hU : ShortRangeKernelOn R 0 T U)
    (hCont : ∀ i j, ContinuousOn (fun u => R u i j) (Icc 0 T))
    (hSym : ∀ u ∈ Icc 0 T, ∀ i j, R u i j = R u j i)
    {g force : ℝ → ι → ℝ} (hg : ContinuousOn g (Icc 0 T))
    (hContF : ContinuousOn force (Ioc 0 T)) (hInt : IntervalIntegrable force volume 0 T)
    (hSol : ∀ s t : ℝ, 0 < s → t ≤ T → ShortRangeForcedSolutionOn R force g (Icc s t))
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : ι) (core : Finset ι) {leakage bound : ℝ} (hBound : 0 ≤ bound)
    (hMass : ∀ u ∈ Ioc 0 t, (∑ j ∈ Finset.univ \ core, |U u t i j|) ≤ leakage)
    (hZero : ∀ u ∈ Ioc 0 T, ∀ j ∈ core, force u j = 0)
    (hForce : ∀ u ∈ Ioc 0 T, ∀ j ∉ core, |force u j| ≤ bound) :
    |g t i-(U 0 t).mulVec (g 0) i| ≤ t*(leakage*bound) := by
  rw [hU.duhamel_of_positiveTime hCont hSym hg hContF hInt hSol ht i,add_sub_cancel_left]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => (U u t).mulVec (force u) i) (a := 0) (b := t) (C := leakage*bound) fun u hu => by
      rw [uIoc_of_le ht.1] at hu
      rw [Real.norm_eq_abs]
      have hu' : u ∈ Ioc (0:ℝ) T := Ioc_subset_Ioc_right ht.2 hu
      exact abs_mulVec_le_of_supported_force (U u t) i core (force u) hBound (hMass u hu)
        (hZero u hu') (hForce u hu')
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1,mul_comm (leakage*bound)] using h

end LevyProbe
