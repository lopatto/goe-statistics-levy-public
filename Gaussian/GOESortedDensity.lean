module

public import Gaussian.GOESortedChambers
public import Gaussian.GOEGUEDensityShape

/-! Weighted Lebesgue densities of ordered tuples and of the ordered unitary model. -/

@[expose] public section

noncomputable section

open Equiv Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- The pushforward of a weighted tuple under sorting has the permuted sum as its density. -/
theorem map_sortDistinctTuple_withDensity {n : ℕ} {f : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (volume.withDensity f).map sortDistinctTuple =
      (volume.restrict (Rigidity.chamber n)).withDensity (fun z => ∑ σ : Perm (Fin n), f (z ∘ σ.symm)) := by
  apply Measure.ext_of_lintegral
  intro H hH
  have hm (σ : Perm (Fin n)) : Measurable (fun z : Fin n → ℝ => z ∘ σ.symm) :=
    Measurable.of_eval fun i => measurable_pi_apply (σ.symm i)
  have hF : Measurable (fun z : Fin n → ℝ => ∑ σ : Perm (Fin n), f (z ∘ σ.symm)) := by
    apply Finset.measurable_sum
    intro σ _
    exact hf.comp (hm σ)
  have hHS : Measurable (fun a : Fin n → ℝ => H (sortDistinctTuple a)) := hH.comp (measurable_sortDistinctTuple n)
  rw [MeasureTheory.lintegral_map hH (measurable_sortDistinctTuple n),
    lintegral_withDensity_eq_lintegral_mul _ hf hHS,
    lintegral_withDensity_eq_lintegral_mul _ hF hH]
  simpa only [Pi.mul_apply, mul_comm] using lintegral_sortDistinctTuple_mul hf hH

/-- The ordered unitary oscillator law, before its single scalar normalization. -/
def orderedGueUnnormalized (n : ℕ) : Measure (Fin n → ℝ) :=
  (volume.restrict (Rigidity.chamber n)).withDensity (fun x => ENNReal.ofReal (gaussianSquaredVandermondeWeight x))

/-- Sorting the normalized determinant model gives a probability multiple of the ordered Gaussian
Vandermonde-squared weight. -/
theorem map_gueOscillatorModel_sort_eq_smul (n : ℕ) :
    ∃ c : ℝ≥0∞, (gueOscillatorModel n).map sortDistinctTuple = c • orderedGueUnnormalized n := by
  obtain ⟨c, hc, heq⟩ := gueOscillatorDensity_eq_pos_mul_vandermonde n
  let f (x : Fin n → ℝ) := ENNReal.ofReal (gueOscillatorDensity n x)
  let g (x : Fin n → ℝ) := ENNReal.ofReal (gaussianSquaredVandermondeWeight x)
  let a : ℝ≥0∞ := (n.factorial : ℝ≥0∞) * ENNReal.ofReal c
  have ha : a ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hf : Measurable f := (measurable_gueOscillatorDensity n).ennreal_ofReal
  have hSum : (fun z : Fin n → ℝ => ∑ σ : Perm (Fin n), f (z ∘ σ.symm)) = a • g := by
    funext z
    have hsym (σ : Perm (Fin n)) : f (z ∘ σ.symm) = f z := by
      unfold f
      rw [gueOscillatorDensity_comp_perm]
    simp_rw [hsym]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have he : f z = ENNReal.ofReal c * g z := by
      unfold f g
      rw [heq, ENNReal.ofReal_mul hc.le]
    rw [he, Pi.smul_apply, smul_eq_mul]
    dsimp [a]
    rw [mul_assoc]
  refine ⟨a, ?_⟩
  change (volume.withDensity f).map sortDistinctTuple = _
  rw [map_sortDistinctTuple_withDensity hf, hSum, withDensity_smul' _ _ ha]
  rfl

end LevyProbe
