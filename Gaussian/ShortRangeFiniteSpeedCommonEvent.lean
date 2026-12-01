module

public import Mathlib.MeasureTheory.Measure.OuterMeasure

/-! One common regular event for the finite family of selected short-cutoff masks. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace LevyProbe

/-- A finite family of Borel two-time events can be used together
with the same original regularity event, without discretizing the
observation times a second time. -/
theorem exists_shortRange_common_finiteSpeed_event
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    (good : Set Ω) (hGood : MeasurableSet good) {ε₀ ε : ℝ≥0∞} (hProbability : P goodᶜ ≤ ε₀)
    (criterion : ι → Ω → Prop)
    (hMask : ∀ k, ∃ G : Set Ω, MeasurableSet G ∧ P Gᶜ ≤ ε ∧ ∀ ω ∈ G, criterion k ω) :
    ∃ G : Set Ω, MeasurableSet G ∧ G ⊆ good ∧
      P Gᶜ ≤ ε₀+(Fintype.card ι:ℝ≥0∞)*ε ∧ ∀ ω ∈ G, ∀ k, criterion k ω := by
  classical
  choose G hMeas hProb hEach using hMask
  let all := ⋂ k, G k
  let common := good ∩ all
  have hAll : MeasurableSet all := MeasurableSet.iInter hMeas
  refine ⟨common,hGood.inter hAll,inter_subset_left,?_,?_⟩
  · have hCompl : allᶜ = ⋃ k, (G k)ᶜ := compl_iInter G
    have hAllProb : P allᶜ ≤ (Fintype.card ι:ℝ≥0∞)*ε := calc
      _ ≤ ∑ k, P (G k)ᶜ := hCompl ▸ measure_iUnion_fintype_le P _
      _ ≤ ∑ _k : ι, ε := Finset.sum_le_sum (fun k _ => hProb k)
      _ = _ := by simp [nsmul_eq_mul]
    change P (good ∩ all)ᶜ ≤ _
    rw [compl_inter]
    exact (measure_union_le _ _).trans (add_le_add hProbability hAllProb)
  · intro ω hω k
    exact hEach k ω (mem_iInter.mp hω.2 k)

end LevyProbe
