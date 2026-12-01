module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-! Realizing almost surely continuous coordinate processes as measurable paths. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace LevyProbe

/-- A coordinatewise almost-everywhere measurable, almost surely continuous process has a
measurable random continuous path version, with one common null set for all times. -/
theorem exists_measurable_continuousPath_version {T E Ω : Type*} [TopologicalSpace T]
    [TopologicalSpace.SeparableSpace T] [TopologicalSpace E] [SecondCountableTopology E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E] [PolishSpace C(T, E)] [Nonempty E]
    [MeasurableSpace Ω] {P : Measure Ω} {X : T → Ω → E}
    (hX : ∀ t, AEMeasurable (X t) P) (hCont : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∃ path : Ω → C(T, E), Measurable path ∧ ∀ᵐ ω ∂P, ∀ t, path ω t = X t ω := by
  classical
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense T
  let _ : Countable D := hDc
  let restrict (f : C(T, E)) (d : D) := f d.val
  have hRestrict : Continuous restrict := continuous_pi fun d => continuous_eval_const d.val
  have hInj : Function.Injective restrict := by
    intro f g he
    exact ContinuousMap.ext (congr_fun (Continuous.ext_on hDd f.continuous g.continuous
      fun t ht => congr_fun he (⟨t,ht⟩ : D)))
  let e : E := Classical.choice ‹Nonempty E›
  let path (ω : Ω) : C(T, E) := if h : Continuous (fun t => X t ω) then ⟨_, h⟩ else .const T e
  have hAE : ∀ᵐ ω ∂P, ∀ t, path ω t = X t ω := hCont.mono fun ω h t => by
    simp only [path, dite_eq_left h]
    rfl
  have hMeasuredD : AEMeasurable (fun ω (d : D) => X d.val ω) P :=
    aemeasurable_pi_iff.2 fun d => hX d.val
  have hPathAEM : AEMeasurable path P :=
    (hRestrict.measurableEmbedding hInj).aemeasurable_comp_iff.1 <|
      hMeasuredD.congr (hAE.mono fun _ he => funext fun d => (he d.val).symm)
  refine ⟨hPathAEM.mk path, hPathAEM.measurable_mk, ?_⟩
  filter_upwards [hPathAEM.ae_eq_mk, hAE] with ω he hpath t
  rw [← he]
  exact hpath t

end LevyProbe
