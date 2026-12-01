module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! Conditional expectation of an integrable function of an independent row and
its measured minor, transported back to the original sample space. -/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- A measure-preserving row/minor split identifies conditional expectation
with integration over the row while keeping the actual minor fixed. -/
theorem condExp_comap_minor_eq_product_kernel {Ω R M E : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace R] [mM : MeasurableSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure R} {Q : Measure M} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {split : Ω → R × M} (hSplit : MeasurePreserving split μ (P.prod Q))
    {H : R × M → E} (hH : StronglyMeasurable H) (hI : Integrable H (P.prod Q)) :
    let minor := Prod.snd ∘ split
    let m := MeasurableSpace.comap minor mM
    μ[(H ∘ split) | m] =ᵐ[μ] fun x => ∫ r, H (r, minor x) ∂P := by
  intro minor
  dsimp only
  let K (y : M) := ∫ r, H (r,y) ∂P
  let G (x : Ω) := K (minor x)
  have hMinor : MeasurePreserving minor μ Q := measurePreserving_snd.comp hSplit
  have hm : MeasurableSpace.comap minor mM ≤ mΩ := hMinor.measurable.comap_le
  have hKM : StronglyMeasurable K := hH.integral_prod_left'
  have hK : Integrable K Q := hI.integral_prod_right
  have hG : Integrable G μ := hMinor.integrable_comp_of_integrable hK
  have hGM : StronglyMeasurable[MeasurableSpace.comap minor mM] G := hKM.comp_measurable (measurable_iff_comap_le.2 le_rfl)
  have hSplitI : Integrable (H ∘ split) μ := hSplit.integrable_comp_of_integrable hI
  refine (ae_eq_condExp_of_forall_setIntegral_eq (μ := μ) (m := MeasurableSpace.comap minor mM) (g := G) hm hSplitI (fun _ _ _ => hG.integrableOn) ?_
    hGM.aestronglyMeasurable).symm
  rintro _ ⟨B,hB,rfl⟩ _
  have hS : MeasurableSet (Prod.snd ⁻¹' B : Set (R × M)) := measurable_snd hB
  have hBM : (∫ x in minor ⁻¹' B, G x ∂μ) = ∫ y in B, K y ∂Q := by
    have h := setIntegral_map (μ := μ) (g := minor) (f := K) hB hKM.aestronglyMeasurable hMinor.measurable.aemeasurable
    rw [hMinor.map_eq] at h
    exact h.symm
  have hSM : (∫ p in Prod.snd ⁻¹' B, H p ∂(P.prod Q)) = ∫ x in minor ⁻¹' B, H (split x) ∂μ := by
    have h := setIntegral_map (μ := μ) (g := split) (f := H) hS hH.aestronglyMeasurable hSplit.measurable.aemeasurable
    rw [hSplit.map_eq] at h
    exact h
  change (∫ x in minor ⁻¹' B, G x ∂μ) = ∫ x in minor ⁻¹' B, H (split x) ∂μ
  rw [hBM,← hSM,← integral_indicator hB,← integral_indicator hS]
  rw [integral_prod_symm _ (hI.indicator hS)]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      exact integral_congr_ae (ae_of_all _ fun r => (indicator_of_mem (show (r,y) ∈ Prod.snd ⁻¹' B from hy) _).symm)
    · rw [indicator_of_notMem hy]
      have hZero (r : R) : (Prod.snd ⁻¹' B).indicator H (r,y) = 0 :=
        indicator_of_notMem (show (r,y) ∉ Prod.snd ⁻¹' B from hy) _
      simp_rw [hZero,integral_zero]

end LevyProbe
