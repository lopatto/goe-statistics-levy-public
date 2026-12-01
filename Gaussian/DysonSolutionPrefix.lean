module

public import Gaussian.DysonSolutionGraph

/-! Causality of the selected compact-window Dyson solution. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- Restrict a compact continuous path to a shorter initial time interval. -/
def restrictDysonWindowPath {n : ℕ} {U T : ℝ} (hUT : U ≤ T)
    (C : DysonWindowPath n T) : DysonWindowPath n U :=
  ⟨fun t => C ⟨t.val,t.property.1,t.property.2.trans hUT⟩,
    C.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

theorem measurable_restrictDysonWindowPath {n : ℕ} {U T : ℝ} (hUT : U ≤ T) :
    Measurable (restrictDysonWindowPath (n:=n) hUT) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  exact ContinuousMap.measurable_eval (⟨t.val,t.property.1,t.property.2.trans hUT⟩ : Icc (0:ℝ) T)

/-- A collision-free solution and its common signal, restricted to an initial time interval,
remain in the Dyson solution graph. -/
theorem restrict_dysonWindowSolutionGraph {n : ℕ} {U T : ℝ} (hU : 0 ≤ U) (hUT : U ≤ T)
    {d : Fin n → ℝ} {C X : DysonWindowPath n T}
    (h : ((d,C),X) ∈ dysonWindowSolutionGraph n (hU.trans hUT)) :
    ((d,restrictDysonWindowPath hUT C),restrictDysonWindowPath hUT X) ∈
      dysonWindowSolutionGraph n hU := by
  let hT := hU.trans hUT
  have hSub : Icc (0:ℝ) U ⊆ Icc 0 T := Icc_subset_Icc_right hUT
  have hEq (Z : DysonWindowPath n T) :
      EqOn (extendDysonWindowPath hU (restrictDysonWindowPath hUT Z))
        (extendDysonWindowPath hT Z) (Icc 0 U) := by
    intro t ht
    rw [extendDysonWindowPath_of_mem hU _ ht,extendDysonWindowPath_of_mem hT _ (hSub ht)]
    rfl
  change extendDysonWindowPath hT X 0 = d ∧
    DysonPathOn T (extendDysonWindowPath hT C) (extendDysonWindowPath hT X) at h
  let F := extendDysonWindowPath hU (restrictDysonWindowPath hUT X)
  let G := extendDysonWindowPath hU (restrictDysonWindowPath hUT C)
  have hFX : EqOn F (extendDysonWindowPath hT X) (Icc 0 U) := hEq X
  have hGC : EqOn G (extendDysonWindowPath hT C) (Icc 0 U) := hEq C
  have hZ := hFX (left_mem_Icc.2 hU)
  change F 0 = d ∧ DysonPathOn U G F
  refine ⟨hZ.trans h.1,⟨(continuous_extendDysonWindowPath hU _).continuousOn,?_,?_⟩⟩
  · intro t ht
    rw [hFX ht]
    exact h.2.strictMono t (hSub ht)
  · intro t ht i
    have hInt : (∫ v in (0:ℝ)..t, dysonRepulsion (F v) i) =
        ∫ v in (0:ℝ)..t, dysonRepulsion (extendDysonWindowPath hT X v) i := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le ht.1] at hv
      exact congrArg (fun z => dysonRepulsion z i) (hEq X ⟨hv.1,hv.2.trans ht.2⟩)
    rw [hFX ht,hZ,hGC ht,hInt]
    exact h.2.integral_eq t (hSub ht) i

/-- The entire solution prefix is a measurable function of the initial configuration and
the signal prefix. The same function works for every collision-free path on every longer
window. -/
theorem exists_dysonWindowSolution_of_prefix {n : ℕ} {U : ℝ} (hU : 0 ≤ U) :
    ∃ F : (Fin n → ℝ) × DysonWindowPath n U → DysonWindowPath n U, Measurable F ∧
      ∀ {T : ℝ} (hUT : U ≤ T) {d : Fin n → ℝ} {C X : DysonWindowPath n T},
        ((d,C),X) ∈ dysonWindowSolutionGraph n (hU.trans hUT) →
        restrictDysonWindowPath hUT X = F (d,restrictDysonWindowPath hUT C) := by
  obtain ⟨F,hF,hOK⟩ := exists_measurable_dysonWindowSolutionMap n hU
  refine ⟨F,hF,?_⟩
  intro T hUT d C X h
  have hPrefix := restrict_dysonWindowSolutionGraph hU hUT h
  have hSelected := hOK (d,restrictDysonWindowPath hUT C)
    ⟨((d,restrictDysonWindowPath hUT C),restrictDysonWindowPath hUT X),hPrefix,rfl⟩
  exact congrArg Prod.snd (injOn_fst_dysonWindowSolutionGraph n hU hPrefix hSelected rfl)

/-- The endpoint of a collision-free Dyson solution is a nonanticipating measurable
functional of the starting array and the driving signal. -/
theorem exists_dysonWindowSolution_eval_of_prefix {n : ℕ} {U : ℝ} (hU : 0 ≤ U) :
    ∃ F : (Fin n → ℝ) × DysonWindowPath n U → Fin n → ℝ, Measurable F ∧
      ∀ {T : ℝ} (hUT : U ≤ T) {d : Fin n → ℝ} {C X : DysonWindowPath n T},
        ((d,C),X) ∈ dysonWindowSolutionGraph n (hU.trans hUT) →
        X ⟨U,hU,hUT⟩ = F (d,restrictDysonWindowPath hUT C) := by
  obtain ⟨F,hF,h⟩ := exists_dysonWindowSolution_of_prefix (n:=n) hU
  let u : Icc (0:ℝ) U := ⟨U,hU,le_rfl⟩
  refine ⟨fun p => F p u,(ContinuousMap.measurable_eval u).comp hF,?_⟩
  intro T hUT d C X hG
  exact congrArg (fun X : DysonWindowPath n U => X u) (h hUT hG)

end LevyProbe
