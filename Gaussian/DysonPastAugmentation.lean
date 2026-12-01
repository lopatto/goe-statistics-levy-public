module

public import Gaussian.DysonClusterProductIncrements
public import TauCeti.Probability.BrownianMotion.Filtered

/-! A.e. factors through matrix history belong to an ambient measurable augmented past. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory

namespace LevyProbe

/-- Retain ambient measurable events that agree almost surely with an event in the raw past. -/
@[instance_reducible]
def dysonAugmentedPast {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (m : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet[mΩ] E ∧ ∃ D, MeasurableSet[m] D ∧ E =ᵐ[P] D
  measurableSet_empty := ⟨@MeasurableSet.empty _ mΩ,∅,@MeasurableSet.empty _ m,.rfl⟩
  measurableSet_compl E hE := by
    obtain ⟨hAmbient,D,hD,hEq⟩ := hE
    refine ⟨hAmbient.compl,Dᶜ,hD.compl,?_⟩
    filter_upwards [hEq] with w hw
    change (w ∉ E) ↔ (w ∉ D)
    exact hw.not
  measurableSet_iUnion E hE := by
    choose D hD hEq using fun k => (hE k).2
    refine ⟨MeasurableSet.iUnion (fun k => (hE k).1),⋃ k, D k,MeasurableSet.iUnion hD,?_⟩
    have hAll := ae_all_iff.mpr hEq
    filter_upwards [hAll] with w hw
    change (w ∈ ⋃ k, E k) ↔ (w ∈ ⋃ k, D k)
    simp only [Set.mem_iUnion]
    exact exists_congr hw

theorem dysonAugmentedPast_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (m : MeasurableSpace Ω) : dysonAugmentedPast P m ≤ mΩ := fun _ h => h.1

theorem dysonAugmentedPast_mono {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) :
    Monotone (dysonAugmentedPast P) := fun _ _ h _ hE => by
  obtain ⟨hAmbient,D,hD,hEq⟩ := hE
  exact ⟨hAmbient,D,h _ hD,hEq⟩

/-- Extend a raw filtration by the ambient measurable events equivalent to raw past events. -/
def dysonAugmentedFiltration {Ω ι : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (m : ι → MeasurableSpace Ω) (hm : Monotone m) : Filtration ι mΩ :=
  ⟨fun t => dysonAugmentedPast P (m t),(dysonAugmentedPast_mono P).comp hm,
    fun t => dysonAugmentedPast_le P (m t)⟩

/-- A globally measurable a.e. modification of a raw-past random variable is adapted to the
augmented past. -/
theorem measurable_dysonAugmentedPast_of_aeEq {Ω A : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace A] {P : Measure Ω} {m : MeasurableSpace Ω} {f g : Ω → A}
    (hf : Measurable[mΩ] f) (hg : Measurable[m] g) (hEq : f =ᵐ[P] g) :
    Measurable[dysonAugmentedPast P m] f := by
  intro E hE
  refine ⟨hf hE,g ⁻¹' E,hg hE,?_⟩
  filter_upwards [hEq] with w hw
  change (f w ∈ E) ↔ (g w ∈ E)
  rw [hw]

/-- Passing to the ambient measurable augmentation preserves independence from the past. -/
theorem indep_dysonAugmentedPast_right {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {m₁ m₂ : MeasurableSpace Ω} (h : Indep m₁ m₂ P) :
    Indep m₁ (dysonAugmentedPast P m₂) P := by
  rw [Indep_iff] at h ⊢
  intro E F hE hF
  obtain ⟨_,D,hD,hEq⟩ := hF
  have hInter : (E ∩ F) =ᵐ[P] (E ∩ D) := by
    filter_upwards [hEq] with w hw
    change ((w ∈ E) ∧ (w ∈ F)) ↔ ((w ∈ E) ∧ (w ∈ D))
    exact and_congr_right (fun _ => hw)
  rw [measure_congr hInter,measure_congr hEq]
  exact h E D hE hD

end LevyProbe
