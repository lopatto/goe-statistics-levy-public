module

public import Gaussian.DysonJointEndpointEvents

/-! Conditional endpoint bounds derived from good starts on the original probability carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LevyProbe

/-- A Borel endpoint event has a measurable conditional Gaussian probability
as a function of the retained initial spectrum. -/
theorem measurable_dysonEndpointConditionalProbability
    {n : ℕ} {t : ℝ} {A : Set ((Fin n → ℝ) × (Fin n → ℝ))} (hA : MeasurableSet A) :
    Measurable (fun d : Fin n → ℝ => ((gaussianFrom (diagonalEntries d) t).map ascendingGOEEigenvalue)
      ((Prod.mk d) ⁻¹' A)) := by
  let F (p : (Fin n → ℝ) × UpperEntries n) :=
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
  have hF : Measurable F := measurable_fst.prodMk
    (hEig.comp ((hDiag.comp measurable_fst).add (hScale.comp measurable_snd)))
  let _ : IsProbabilityMeasure (goe n) := goeProbability n
  have hM := measurable_measure_prodMk_left_finite (ν := goe n) (hF hA)
  have hEq : (fun d : Fin n → ℝ => goe n ((Prod.mk d) ⁻¹' (F ⁻¹' A))) =
      fun d => ((gaussianFrom (diagonalEntries d) t).map ascendingGOEEigenvalue) ((Prod.mk d) ⁻¹' A) := by
    funext d
    let L := fun G : UpperEntries n => diagonalEntries d+Real.sqrt t • G
    have hL : Measurable L := measurable_const.add hScale
    have hB : MeasurableSet ((Prod.mk d) ⁻¹' A) := measurable_prodMk_left hA
    change goe n ((fun G => ascendingGOEEigenvalue (L G)) ⁻¹' ((Prod.mk d) ⁻¹' A)) =
      ((goe n).map L).map ascendingGOEEigenvalue ((Prod.mk d) ⁻¹' A)
    rw [Measure.map_map hEig hL,Measure.map_apply (hEig.comp hL) hB]
    rfl
  rwa [hEq] at hM

/-- A conditional tail bound on the original good event suffices. The
hypotheses behind the tail need not form a Borel predicate on diagonal
vectors. -/
theorem measure_dysonEndpointEvent_le_of_carrier_good
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D Z : Ω → Fin n → ℝ} {t : ℝ}
    (hLaw : HasLaw (fun ω => (D ω,Z ω))
      (((P.map D).prod (goe n)).map (fun p : (Fin n → ℝ) × UpperEntries n =>
        (p.1,ascendingGOEEigenvalue (diagonalEntries p.1+Real.sqrt t • p.2)))) P)
    {A : Set ((Fin n → ℝ) × (Fin n → ℝ))} (hA : MeasurableSet A)
    (good : Set Ω) {εStart ε : ℝ≥0∞} (hStart : P goodᶜ ≤ εStart)
    (hTail : ∀ ω ∈ good, ((gaussianFrom (diagonalEntries (D ω)) t).map ascendingGOEEigenvalue)
      ((Prod.mk (D ω)) ⁻¹' A) ≤ ε) : P {ω | (D ω,Z ω) ∈ A} ≤ εStart+ε := by
  let goodD := {d : Fin n → ℝ | ((gaussianFrom (diagonalEntries d) t).map ascendingGOEEigenvalue)
    ((Prod.mk d) ⁻¹' A) ≤ ε}
  have hGood : MeasurableSet goodD := measurableSet_le
    (measurable_dysonEndpointConditionalProbability (t := t) hA) measurable_const
  refine measure_dysonEndpointEvent_le_of_good_starts hLaw hA hGood ?_ (fun d hd => hd)
  refine (measure_mono ?_).trans hStart
  intro ω hBad hGood
  exact hBad (hTail ω hGood)

end LevyProbe
