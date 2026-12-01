module

public import Gaussian.DysonWindowClosedExit

/-! Stopped compact-time path observations and their prefix dependence. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Topology

namespace LevyProbe

/-- Stop a continuous path at a given time, holding its last value afterward. -/
def stopDysonWindowPathAt {n : ℕ} {T : ℝ} (X : DysonWindowPath n T) (τ : Icc (0:ℝ) T) :
    DysonWindowPath n T :=
  ⟨fun t => X ⟨min t.val τ.val,le_min t.property.1 τ.property.1,(min_le_left _ _).trans t.property.2⟩,
    X.continuous.comp ((continuous_subtype_val.min continuous_const).subtype_mk _)⟩

theorem measurable_stopDysonWindowPathAt {n : ℕ} {T : ℝ} :
    Measurable (fun p : DysonWindowPath n T × Icc (0:ℝ) T => stopDysonWindowPathAt p.1 p.2) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  let a (p : DysonWindowPath n T × Icc (0:ℝ) T) : Icc (0:ℝ) T :=
    ⟨min t.val p.2.val,le_min t.property.1 p.2.property.1,(min_le_left _ _).trans t.property.2⟩
  have hA : Continuous a := (continuous_const.min (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  exact (continuous_eval.comp (continuous_fst.prodMk hA)).measurable

/-- The path stopped at its first closed-set hit. -/
def dysonWindowClosedStopped {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {A : Set (Fin n → ℝ)}
    (hA : IsClosed A) (X : DysonWindowPath n T) : DysonWindowPath n T :=
  stopDysonWindowPathAt X ⟨dysonWindowFirstHit hT A X,dysonWindowFirstHit_mem_Icc hT hA X⟩

theorem measurable_dysonWindowClosedStopped {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {A : Set (Fin n → ℝ)} (hA : IsClosed A) :
    Measurable (dysonWindowClosedStopped hT hA) :=
  measurable_stopDysonWindowPathAt.comp (measurable_id.prodMk
    ((measurable_dysonWindowFirstHit hT hA).subtype_mk (h:=fun X => dysonWindowFirstHit_mem_Icc hT hA X)))

/-- Before the first hit the stopped and original paths agree. -/
theorem dysonWindowClosedStopped_eval_of_le {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {A : Set (Fin n → ℝ)} (hA : IsClosed A) (X : DysonWindowPath n T)
    (t : Icc (0:ℝ) T) (ht : t.val ≤ dysonWindowFirstHit hT A X) :
    dysonWindowClosedStopped hT hA X t = X t := by
  unfold dysonWindowClosedStopped stopDysonWindowPathAt
  apply congrArg X
  apply Subtype.ext
  exact min_eq_left ht

/-- The stopped prefix can be computed from the original prefix without seeing later times. -/
theorem dysonWindowClosedStopped_restrict {n : ℕ} {U T : ℝ} (hU : 0 ≤ U) (hUT : U ≤ T)
    {A : Set (Fin n → ℝ)} (hA : IsClosed A) (X : DysonWindowPath n T) :
    restrictDysonWindowPath hUT (dysonWindowClosedStopped (hU.trans hUT) hA X) =
      dysonWindowClosedStopped hU hA (restrictDysonWindowPath hUT X) := by
  apply ContinuousMap.ext
  intro t
  unfold dysonWindowClosedStopped stopDysonWindowPathAt restrictDysonWindowPath
  apply congrArg X
  apply Subtype.ext
  change min t.val (dysonWindowFirstHit (hU.trans hUT) A X) =
    min t.val (dysonWindowFirstHit hU A (restrictDysonWindowPath hUT X))
  rw [dysonWindowFirstHit_restrict hU hUT hA X,← min_assoc,min_eq_left t.property.2]

end LevyProbe
