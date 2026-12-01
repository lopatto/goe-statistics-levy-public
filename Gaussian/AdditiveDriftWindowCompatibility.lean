module

public import Gaussian.AdditiveDriftWindowMap

/-! Solutions under two drift cutoffs agree on every prefix where one sees the same drift. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval NNReal

namespace LevyProbe

/-- The solution only uses the values of the drift along the observed path. -/
theorem AdditiveDriftWindowSolves.congr_drift {n : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {R R' : (Fin n → ℝ) → Fin n → ℝ} {z : Fin n → ℝ} {C X : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves hT R z C X) (hAgree : ∀ t, R (X t) = R' (X t)) :
    AdditiveDriftWindowSolves hT R' z C X := by
  intro t
  have hEq : (∫ v in (0:ℝ)..t.val, R (extendDysonWindowPath hT X v)) =
      ∫ v in (0:ℝ)..t.val, R' (extendDysonWindowPath hT X v) := by
    apply intervalIntegral.integral_congr
    intro v _
    exact hAgree (projIcc 0 T hT v)
  rw [← hEq]
  exact hX t

/-- Two different capped drifts give the same path up to any time on which the caps agree
along one observed solution. Equality of the driving signals is only needed on that prefix. -/
theorem AdditiveDriftWindowSolves.restrict_eq_of_drift_agrees
    {n : ℕ} {U T : ℝ} (hU : 0 ≤ U) (hUT : U ≤ T)
    {R R' : (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0} (hR' : LipschitzWith K R')
    {z : Fin n → ℝ} {C D X Y : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves (hU.trans hUT) R z C X)
    (hY : AdditiveDriftWindowSolves (hU.trans hUT) R' z D Y)
    (hW : restrictDysonWindowPath hUT C = restrictDysonWindowPath hUT D)
    (hAgree : ∀ t : Icc (0:ℝ) U, R (X ⟨t.val,t.property.1,t.property.2.trans hUT⟩) =
      R' (X ⟨t.val,t.property.1,t.property.2.trans hUT⟩)) :
    restrictDysonWindowPath hUT X = restrictDysonWindowPath hUT Y := by
  have hX' := (hX.restrict hU hUT).congr_drift hAgree
  rw [hW] at hX'
  exact hX'.eq_of_same_input hR' (hY.restrict hU hUT)

end LevyProbe
