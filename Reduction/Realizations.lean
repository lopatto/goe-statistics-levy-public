module

public import Reduction.Ensembles
public import Reduction.EventMeasurability
public import Reduction.SpectrumMeasurability

/-! The manuscript's events and expectations agree on arbitrary realizations
with the corresponding values for the canonical finite product laws. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace LevyProbe

/-- `momentassumption`, `eigenvectors12`, `eigenvectors02`: equality of failure
probabilities for any independent upper-array realization. -/
theorem delocalizationMeasure_of_realization {α : ℝ} (law : EntryLaw α) {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (X : UpperIndex n → Ω → ℝ)
    (hX : ∀ i, AEMeasurable (X i) μ) (hIndep : iIndepFun X μ)
    (hLaw : ∀ i, μ.map (X i) = scaledEntryLaw law n) {K : Set ℝ} (hK : IsCompact K) (δ : ℝ) :
    μ ((fun ω i => X i ω) ⁻¹' delocalizationFailure K δ) =
      (levySequence law n) (delocalizationFailure K δ) := by
  rw [← independentUpperLaw law X hX hIndep hLaw,
    Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval hX)
      (measurableSet_delocalizationFailure hK δ)]

/-- `momentassumption`, `correlation`: the factorial expectation for any
independent upper-array realization is the canonical correlation integral. -/
theorem correlationIntegral_of_realization {α : ℝ} (law : EntryLaw α) {n k : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (X : UpperIndex n → Ω → ℝ)
    (hX : ∀ i, AEMeasurable (X i) μ) (hIndep : iIndepFun X μ)
    (hLaw : ∀ i, μ.map (X i) = scaledEntryLaw law n)
    (F : (Fin k → ℝ) → ℝ) (hF : Measurable F) {M : ℝ} (hM : ∀ a, ‖F a‖ ≤ M) :
    (∫ ω, ∑ ι : Fin k ↪ Fin n, F (fun j => eigenvalue (fun i => X i ω) (ι j)) ∂μ) =
      ∫ a, F a ∂(correlation (levySequence law n) k) := by
  classical
  let test (x : UpperEntries n) := ∑ ι : Fin k ↪ Fin n, F (fun j => eigenvalue x (ι j))
  have hm : Measurable test := by
    apply Finset.measurable_sum
    intro ι _
    exact hF.comp (Measurable.of_eval fun j => measurable_eigenvalue (ι j))
  have h := integral_map (AEMeasurable.of_eval hX) hm.aestronglyMeasurable
  rw [independentUpperLaw law X hX hIndep hLaw] at h
  rw [integral_correlation _ F hF hM]
  exact h.symm

end LevyProbe
