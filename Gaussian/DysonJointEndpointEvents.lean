module

public import Gaussian.DysonGOEWindowCoupling

/-! Borel start-and-endpoint events use the exact conditional diagonal Gaussian law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace LevyProbe

/-- The retained start-and-endpoint law disintegrates a jointly Borel event into
the exact diagonal-start Gaussian endpoint probabilities. -/
theorem measure_dysonEndpointEvent_eq_lintegral
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D Z : Ω → Fin n → ℝ} {t : ℝ}
    (hLaw : HasLaw (fun ω => (D ω,Z ω))
      (((P.map D).prod (goe n)).map (fun p : (Fin n → ℝ) × UpperEntries n =>
        (p.1,ascendingGOEEigenvalue (diagonalEntries p.1+Real.sqrt t • p.2)))) P)
    {A : Set ((Fin n → ℝ) × (Fin n → ℝ))} (hA : MeasurableSet A) :
    P {ω | (D ω,Z ω) ∈ A} = ∫⁻ d, ((gaussianFrom (diagonalEntries d) t).map ascendingGOEEigenvalue)
      ((Prod.mk d) ⁻¹' A) ∂(P.map D) := by
  let K (p : (Fin n → ℝ) × UpperEntries n) :=
    (p.1,ascendingGOEEigenvalue (diagonalEntries p.1+Real.sqrt t • p.2))
  have hDiag : Measurable (diagonalEntries (n:=n)) := by
    apply Measurable.of_eval
    intro q
    unfold diagonalEntries
    split_ifs <;> fun_prop
  have hScale : Measurable (fun ξ : UpperEntries n => Real.sqrt t • ξ) := by
    apply Measurable.of_eval
    intro q
    exact (measurable_pi_apply q).const_mul _
  have hEig := (continuous_ascendingGOEEigenvalues n).measurable
  have hK : Measurable K := measurable_fst.prodMk
    (hEig.comp ((hDiag.comp measurable_fst).add (hScale.comp measurable_snd)))
  have hLaw' : HasLaw (fun ω => (D ω,Z ω)) (((P.map D).prod (goe n)).map K) P := hLaw
  have hEvent : P {ω | (D ω,Z ω) ∈ A} = (((P.map D).prod (goe n)).map K) A :=
    hLaw'.measure_eq (p:=fun v => v ∈ A) hA
  rw [hEvent,Measure.map_apply hK hA,Measure.prod_apply (hK hA)]
  apply lintegral_congr
  intro d
  let L (ξ : UpperEntries n) := diagonalEntries d+Real.sqrt t • ξ
  have hL : Measurable L := measurable_const.add hScale
  have hB : MeasurableSet ((Prod.mk d) ⁻¹' A) := measurable_prodMk_left hA
  change goe n ((fun ξ => ascendingGOEEigenvalue (L ξ)) ⁻¹' ((Prod.mk d) ⁻¹' A)) = _
  change _ = ((goe n).map L).map ascendingGOEEigenvalue ((Prod.mk d) ⁻¹' A)
  rw [Measure.map_map hEig hL,Measure.map_apply (hEig.comp hL) hB]
  rfl

/-- A fixed-start Gaussian tail on good starting arrays plus the probability of a
good-start failure controls the event on the actual coupled carrier. -/
theorem measure_dysonEndpointEvent_le_of_good_starts
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D Z : Ω → Fin n → ℝ} {t : ℝ}
    (hLaw : HasLaw (fun ω => (D ω,Z ω))
      (((P.map D).prod (goe n)).map (fun p : (Fin n → ℝ) × UpperEntries n =>
        (p.1,ascendingGOEEigenvalue (diagonalEntries p.1+Real.sqrt t • p.2)))) P)
    {A : Set ((Fin n → ℝ) × (Fin n → ℝ))} (hA : MeasurableSet A)
    {good : Set (Fin n → ℝ)} (hGood : MeasurableSet good) {εStart ε : ℝ≥0∞}
    (hStart : P {ω | D ω ∉ good} ≤ εStart)
    (hTail : ∀ d ∈ good, ((gaussianFrom (diagonalEntries d) t).map ascendingGOEEigenvalue)
      ((Prod.mk d) ⁻¹' A) ≤ ε) : P {ω | (D ω,Z ω) ∈ A} ≤ εStart+ε := by
  let E := A ∩ Prod.fst ⁻¹' good
  have hE : MeasurableSet E := hA.inter (measurable_fst hGood)
  have hD : AEMeasurable D P := measurable_fst.comp_aemeasurable hLaw.aemeasurable
  let _ : IsProbabilityMeasure (P.map D) := (Measure.isProbabilityMeasure_map_iff hD).2 inferInstance
  have hB : P {ω | (D ω,Z ω) ∈ E} ≤ ε := by
    rw [measure_dysonEndpointEvent_eq_lintegral hLaw hE]
    calc
      _ ≤ ∫⁻ _ : (Fin n → ℝ), ε ∂(P.map D) := by
        apply lintegral_mono
        intro d
        change ((gaussianFrom (diagonalEntries d) t).map ascendingGOEEigenvalue)
          ((Prod.mk d) ⁻¹' E) ≤ ε
        by_cases hd : d ∈ good
        · have hEq : (Prod.mk d) ⁻¹' E = (Prod.mk d) ⁻¹' A := by
            ext z
            simp [E,hd]
          rw [hEq]
          exact hTail d hd
        · have hEq : (Prod.mk d) ⁻¹' E = ∅ := by ext z; simp [E,hd]
          rw [hEq,measure_empty]
          exact zero_le
      _ = ε := by simp
  have hSub : {ω | (D ω,Z ω) ∈ A} ⊆ {ω | D ω ∉ good} ∪ {ω | (D ω,Z ω) ∈ E} := by
    intro ω hω
    by_cases hd : D ω ∈ good
    · exact Set.mem_union_right _ ⟨hω,hd⟩
    · exact Set.mem_union_left _ hd
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add hStart hB))

end LevyProbe
