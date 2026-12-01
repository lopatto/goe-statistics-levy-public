module

public import Gaussian.GOEHermiteModel
public import Gaussian.GOEKernelTransport
import Reduction.SpectrumMeasurability

/-! The exact squared even GOE kernel determinant represents the
finite factorial density under the manuscript's GOE matrix law. -/

@[expose] public section

noncomputable section

open Equiv Filter MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- A permutation of the ambient tuple preserves the ordered factorial sum. -/
theorem tupleFactorialSum_comp_perm {n k : ℕ} (F : (Fin k → ℝ) → ℝ) (a : Fin n → ℝ)
    (σ : Perm (Fin n)) : tupleFactorialSum F (a ∘ σ) = tupleFactorialSum F a := by
  unfold tupleFactorialSum
  exact (embeddingCongr (Equiv.refl (Fin k)) σ).sum_comp (fun ρ => F (a ∘ ρ))

private theorem measurable_tupleFactorialSum {n k : ℕ} {F : (Fin k → ℝ) → ℝ} (hF : Measurable F) :
    Measurable (tupleFactorialSum (n := n) F) := by
  change Measurable (fun a : Fin n → ℝ => ∑ ρ : Fin k ↪ Fin n, F (a ∘ ρ))
  exact Finset.measurable_sum _ (fun ρ _ => hF.comp (Measurable.of_eval fun i => measurable_pi_apply (ρ i)))

/-- The Hermite oscillator eigenvalue law represents the original GOE
correlation test after the exact oscillator rescaling. -/
theorem integral_correlation_goe_oscillator_eq_ordered {n k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : Measurable F) {M : ℝ} (hM : ∀ a, ‖F a‖ ≤ M) :
    (∫ a, F (fun i => Real.sqrt ((n : ℝ) / 2) * a i) ∂correlation (goe n) k) =
      ∫ a, tupleFactorialSum F a ∂orderedGoeOscillatorLaw n := by
  let d := Real.sqrt ((n : ℝ) / 2)
  have hS : Measurable (fun a : Fin n → ℝ => d • a) := by fun_prop
  have hA : Measurable (ascendingGOEEigenvalue (n := n)) :=
    Measurable.of_eval fun i => measurable_sortedEigenvalue i.rev
  have hScale : Measurable (fun a : Fin k → ℝ => fun i => d * a i) := by fun_prop
  have hF' : Measurable (fun a : Fin k → ℝ => F (fun i => d * a i)) :=
    hF.comp hScale
  rw [orderedGoeOscillatorLaw, Measure.map_map hS hA,
    integral_map (hS.comp hA).aemeasurable (measurable_tupleFactorialSum hF).aestronglyMeasurable,
    integral_correlation (goe n) _ hF' (fun a => hM _)]
  apply integral_congr_ae
  filter_upwards with x
  obtain ⟨σ, hσ⟩ := exists_perm_ascendingGOEEigenvalue x
  change tupleFactorialSum F (d • eigenvalue x) = tupleFactorialSum F (d • ascendingGOEEigenvalue x)
  rw [hσ]
  exact (tupleFactorialSum_comp_perm F (d • eigenvalue x) σ).symm

/-- A bounded factorial test has the same expectation in the ordered and
unordered oscillator descriptions. -/
theorem integral_tupleFactorialSum_ordered_eq_hermiteModel {n k : ℕ} (hn : 0 < n)
    {F : (Fin k → ℝ) → ℝ} (hF : Measurable F) :
    (∫ a, tupleFactorialSum F a ∂orderedGoeOscillatorLaw n) =
      ∫ a, tupleFactorialSum F a ∂goeHermiteModel n := by
  rw [← map_goeHermiteModel_sortDistinctTuple hn,
    integral_map (measurable_sortDistinctTuple n).aemeasurable
      (measurable_tupleFactorialSum hF).aestronglyMeasurable]
  apply integral_congr_ae
  have hInj : ∀ᵐ a ∂goeHermiteModel n, Function.Injective a :=
    (withDensity_absolutelyContinuous volume _).ae_le (ae_injective_tuple_volume n)
  filter_upwards [hInj] with a ha
  let σ := _root_.Tuple.sort a
  have hσ : a ∈ permutationChamber σ :=
    (_root_.Tuple.monotone_sort a).strictMono_of_injective (ha.comp σ.injective)
  rw [sortDistinctTuple_eq_of_mem hσ, tupleFactorialSum_comp_perm]

/-- `universalityperturbation2`: the tested leading atom coefficient equals
the oscillator-scaled finite GOE factorial measure. -/
theorem integral_correlation_goe_oscillator_eq_atom {n k : ℕ} (hn : 0 < n)
    {F : (Fin k → ℝ) → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ a, ‖F a‖ ≤ M) :
    (∫ a, F (fun i => Real.sqrt ((n : ℝ) / 2) * a i) ∂correlation (goe n) k) =
      ∫ a, F a * goeAtomPartitionCoefficient n a := by
  rw [integral_correlation_goe_oscillator_eq_ordered hF hM,
    integral_tupleFactorialSum_ordered_eq_hermiteModel hn hF,
    integral_goeHermiteModel, integral_mul_goeAtomPartitionCoefficient hF hM]

/-- `universalityperturbation2`: the raw finite even-GOE kernel identity of
Tracy–Widom, Section II, holds for the manuscript GOE factorial measure. -/
theorem rawEvenGOEHermiteKernelIdentity : RawEvenGOEHermiteKernelIdentity := by
  intro n k hk hkn he
  obtain ⟨m, hm⟩ := he
  have hn : 0 < n := hk.trans_le hkn
  have hm' : 0 < m := by omega
  have hnm : n = m * 2 := by omega
  rw [hnm] at hn ⊢
  refine ⟨goeAtomPartitionCoefficient (m * 2), measurable_goeAtomPartitionCoefficient _ _, ?_, ?_⟩
  · exact ae_of_all _ fun a =>
      ⟨goeAtomPartitionCoefficient_nonneg a, sq_goeAtomPartitionCoefficient_eq_rawKernel hm' a⟩
  · intro F hF hsupp
    obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hF.continuous
    exact integral_correlation_goe_oscillator_eq_atom hn hF.continuous.measurable hM

/-- `universalityperturbation2`: the finite even-GOE factorial density has
the exact squared kernel determinant in the manuscript's unfolded coordinates. -/
theorem evenGOEHermiteKernelIdentity : EvenGOEHermiteKernelIdentity :=
  evenGOEHermiteKernelIdentity_of_raw rawEvenGOEHermiteKernelIdentity

end LevyProbe
