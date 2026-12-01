module

public import Mathlib.MeasureTheory.Measure.Real

/-! An exact measurable common event from a restricted almost-sure assertion. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- A restricted almost-sure assertion and an additional exceptional set
hold together on a measurable subset of the original good event. Its
probability loss is exactly bounded by the two original failure masses. -/
theorem exists_measurable_commonGood_of_ae_restrict
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsFiniteMeasure Q]
    {good bad : Set Ω} (hGood : NullMeasurableSet good Q) {Properties : Ω → Prop}
    (hProperties : ∀ᵐ ω ∂(Q.restrict good), Properties ω) :
    ∃ common : Set Ω, MeasurableSet common ∧ common ⊆ good ∧ Disjoint common bad ∧
      (∀ ω ∈ common, Properties ω) ∧
      Q.real commonᶜ ≤ Q.real goodᶜ+Q.real bad := by
  classical
  let F := {ω | ω ∈ good ∧ ¬ Properties ω}
  have hProp : ∀ᵐ ω ∂Q, ω ∈ good → Properties ω := (ae_restrict_iff'₀ hGood).mp hProperties
  have hZero : Q F = 0 := by simpa only [F,not_imp] using ae_iff.mp hProp
  let badAll := goodᶜ ∪ (bad ∪ F)
  let common := (toMeasurable Q badAll)ᶜ
  have hCover : badAll ⊆ toMeasurable Q badAll := subset_toMeasurable Q badAll
  have hNot (ω : Ω) (hω : ω ∈ common) : ω ∉ badAll := fun h => hω (hCover h)
  have hG : common ⊆ good := fun ω hω => of_not_not fun h => hNot ω hω (Or.inl h)
  refine ⟨common,(measurableSet_toMeasurable Q badAll).compl,hG,?_ ,?_,?_⟩
  · exact Set.disjoint_left.mpr fun ω hω hbad => hNot ω hω (Or.inr (Or.inl hbad))
  · exact fun ω hω => of_not_not fun h => hNot ω hω (Or.inr (Or.inr ⟨hG hω,h⟩))
  · have hReal : Q.real commonᶜ = Q.real badAll := by
      simp only [common,compl_compl,Measure.real,measure_toMeasurable]
    have hZ : Q.real F = 0 := by simp only [Measure.real,hZero,ENNReal.toReal_zero]
    rw [hReal]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl
      ((measureReal_union_le _ _).trans_eq (by rw [hZ,add_zero])))

end LevyProbe
