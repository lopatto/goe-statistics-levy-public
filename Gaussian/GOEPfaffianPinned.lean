module

public import Mathlib.MeasureTheory.Integral.Pi

/-! Product integration with a finite family of atom-pinned coordinates. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace LevyProbe

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]

private theorem pi_dirac_eq_dirac_tuple (a : ι → X) :
    Measure.pi (fun i : ι => Measure.dirac (a i)) = Measure.dirac a := by
  classical
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.dirac_apply' _ (MeasurableSet.pi Set.countable_univ fun i _ => hs i)]
  by_cases h : ∀ i, a i ∈ s i
  · simp [Set.mem_pi, h, Measure.dirac_apply', hs]
  · have hmem : a ∉ Set.pi Set.univ s := by simpa [Set.mem_pi] using h
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hz : Measure.dirac (a i) (s i) = 0 := by
      simp [Measure.dirac_apply' _ (hs i), hi]
    have hp : (∏ j : ι, Measure.dirac (a j) (s j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    simp [hmem, hp]

/-- Integrating with a Dirac measure at each left coordinate evaluates those coordinates
at the prescribed atoms and integrates only the remaining coordinates. -/
theorem integral_pi_sum_dirac_left [MeasurableSingletonClass X]
    (μ : κ → Measure X) [∀ i, SigmaFinite (μ i)] (a : ι → X)
    (f : (ι ⊕ κ → X) → ℝ) :
    (∫ x, f x ∂(Measure.pi (Sum.elim (fun i => Measure.dirac (a i)) μ))) =
      ∫ y : κ → X, f (Sum.elim a y) ∂(Measure.pi μ) := by
  let ρ : (ι ⊕ κ) → Measure X := Sum.elim (fun i => Measure.dirac (a i)) μ
  let (j : ι ⊕ κ) : SigmaFinite (ρ j) := by
    cases j with
    | inl i => exact inferInstanceAs (SigmaFinite (Measure.dirac (a i)))
    | inr i => exact inferInstanceAs (SigmaFinite (μ i))
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => X)).symm
  have he : MeasurePreserving e
      ((Measure.pi (fun i : ι => Measure.dirac (a i))).prod (Measure.pi μ))
      (Measure.pi ρ) := measurePreserving_sumPiEquivProdPi_symm ρ
  rw [← he.integral_comp' f, pi_dirac_eq_dirac_tuple, Measure.dirac_prod]
  rw [(measurableEmbedding_prodMk_left a).integral_map]
  rfl

end LevyProbe
