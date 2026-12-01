module

public import Gaussian.GOEAtomAssignments
public import Gaussian.GOEPfaffianPinned
import Mathlib.Logic.Equiv.Set

/-! Pinned atom assignments are the exact fixed/free marginal integrals
at the coordinates of the ordered injection. -/

@[expose] public section

noncomputable section

open Equiv Filter MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The coordinates outside an ordered embedding are exactly its complement. -/
abbrev GOEFreeAtomIndex {k n : ℕ} (ρ : Fin k ↪ Fin n) := ((Set.range ρ)ᶜ : Set (Fin n))

/-- The reindexing that puts every fixed atom before the free coordinates. -/
def goeAtomSplit {k n : ℕ} (ρ : Fin k ↪ Fin n) : Fin k ⊕ GOEFreeAtomIndex ρ ≃ Fin n := by
  classical
  exact ((Equiv.ofInjective ρ ρ.injective).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range ρ))

@[simp] theorem goeAtomSplit_inl {k n : ℕ} (ρ : Fin k ↪ Fin n) (i : Fin k) :
    goeAtomSplit ρ (Sum.inl i) = ρ i := rfl

@[simp] theorem goeAtomSplit_inr {k n : ℕ} (ρ : Fin k ↪ Fin n) (i : GOEFreeAtomIndex ρ) :
    goeAtomSplit ρ (Sum.inr i) = i := rfl

/-- The measurable coordinate merge of the fixed and free tuples. -/
private def goeAtomMerge {k n : ℕ} (ρ : Fin k ↪ Fin n) :
    ((Fin k → ℝ) × (GOEFreeAtomIndex ρ → ℝ)) ≃ᵐ (Fin n → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ GOEFreeAtomIndex ρ => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) (goeAtomSplit ρ))

private theorem goeAtomMerge_apply {k n : ℕ} (ρ : Fin k ↪ Fin n)
    (v : (Fin k → ℝ) × (GOEFreeAtomIndex ρ → ℝ)) :
    goeAtomMerge ρ v = fun i => Sum.elim v.1 v.2 ((goeAtomSplit ρ).symm i) := by
  funext i
  change MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) (goeAtomSplit ρ) (Sum.elim v.1 v.2) i = _
  simpa only [Equiv.apply_symm_apply] using MeasurableEquiv.piCongrLeft_apply_apply (goeAtomSplit ρ)
    (β := fun _ : Fin n => ℝ) (Sum.elim v.1 v.2) ((goeAtomSplit ρ).symm i)

private theorem measurePreserving_goeAtomMerge {k n : ℕ} (ρ : Fin k ↪ Fin n) :
    MeasurePreserving (goeAtomMerge ρ)
      ((volume : Measure (Fin k → ℝ)).prod (volume : Measure (GOEFreeAtomIndex ρ → ℝ))) volume :=
  (measurePreserving_piCongrLeft (μ := fun _ : Fin n => (volume : Measure ℝ)) (goeAtomSplit ρ)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ GOEFreeAtomIndex ρ => (volume : Measure ℝ)))

/-- `universalityperturbation2`: an ordered assignment integral fixes its
embedded coordinates at the atoms and integrates the remaining coordinates
against ordinary volume. -/
theorem integral_goeAtomAssignment_eq_free {k n : ℕ} (ρ : Fin k ↪ Fin n) (a : Fin k → ℝ)
    (f : (Fin n → ℝ) → ℝ) :
    (∫ x, f x ∂(Measure.pi fun i => goeAtomFactor a (goeAtomAssignment ρ i))) =
      ∫ y : GOEFreeAtomIndex ρ → ℝ, f (fun i => Sum.elim a y ((goeAtomSplit ρ).symm i)) := by
  classical
  let e := goeAtomSplit ρ
  let μ (i : Fin n) := goeAtomFactor a (goeAtomAssignment ρ i)
  let ζ := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e
  have hμ : (fun i => μ (e i)) =
      Sum.elim (fun j => Measure.dirac (a j)) (fun _ : GOEFreeAtomIndex ρ => (volume : Measure ℝ)) := by
    funext i
    cases i with
    | inl j =>
      change goeAtomFactor a (goeAtomAssignment ρ (ρ j)) = Measure.dirac (a j)
      rw [(goeAtomAssignment_eq_some_iff _ _ _).2 rfl,goeAtomFactor]
    | inr j =>
      change goeAtomFactor a (goeAtomAssignment ρ j) = volume
      have h : goeAtomAssignment ρ j = none := by
        cases hj : goeAtomAssignment ρ j with
        | none => rfl
        | some l =>
          have hl := (goeAtomAssignment_eq_some_iff _ _ _).1 hj
          exact False.elim (j.2 ⟨l,hl⟩)
      rw [h,goeAtomFactor]
  have hp : MeasurePreserving ζ (Measure.pi fun i => μ (e i)) (Measure.pi μ) :=
    measurePreserving_piCongrLeft (μ := μ) e
  change (∫ x, f x ∂(Measure.pi μ)) = _
  rw [← hp.integral_comp' f,hμ,integral_pi_sum_dirac_left]
  apply integral_congr_ae
  filter_upwards with y
  congr 1
  funext i
  simpa only [Equiv.apply_symm_apply] using
    MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ : Fin n => ℝ) (Sum.elim a y) (e.symm i)

/-- `universalityperturbation2`: an ordered assignment integral is measurable as
a function of the fixed coordinates. -/
theorem measurable_goeAtomAssignmentIntegral {k n : ℕ} (ρ : Fin k ↪ Fin n)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (fun a : Fin k → ℝ =>
      ∫ x, f x ∂(Measure.pi fun i => goeAtomFactor a (goeAtomAssignment ρ i))) := by
  simp_rw [integral_goeAtomAssignment_eq_free, ← goeAtomMerge_apply ρ (_, _)]
  exact (hf.comp (goeAtomMerge ρ).measurable).stronglyMeasurable.integral_prod_right'.measurable

/-- `universalityperturbation2`: an integrable weight has integrable ordered
assignment marginals. -/
theorem integrable_goeAtomAssignmentIntegral {k n : ℕ} (ρ : Fin k ↪ Fin n)
    {f : (Fin n → ℝ) → ℝ} (hf : Integrable f) :
    Integrable (fun a : Fin k → ℝ =>
      ∫ x, f x ∂(Measure.pi fun i => goeAtomFactor a (goeAtomAssignment ρ i))) := by
  simp_rw [integral_goeAtomAssignment_eq_free, ← goeAtomMerge_apply ρ (_, _)]
  have h := ((measurePreserving_goeAtomMerge ρ).integrable_comp_emb
    (goeAtomMerge ρ).measurableEmbedding).mpr hf
  exact h.integral_prod_left

/-- `universalityperturbation2`: the Fubini pairing of a test with one
atom assignment is the integral with that ordered embedding marked. -/
theorem integral_mul_goeAtomAssignment_eq_embedding {k n : ℕ} (ρ : Fin k ↪ Fin n)
    (F : (Fin k → ℝ) → ℝ) (f : (Fin n → ℝ) → ℝ)
    (hInt : Integrable (fun x : Fin n → ℝ => F (x ∘ ρ) * f x)) :
    (∫ a : Fin k → ℝ, F a *
        (∫ x, f x ∂(Measure.pi fun i => goeAtomFactor a (goeAtomAssignment ρ i)))) =
      ∫ x : Fin n → ℝ, F (x ∘ ρ) * f x := by
  classical
  let s := goeAtomSplit ρ
  have hτ := measurePreserving_goeAtomMerge ρ
  have hInt' := (hτ.integrable_comp_emb (goeAtomMerge ρ).measurableEmbedding).mpr hInt
  rw [← hτ.integral_comp' (fun x : Fin n → ℝ => F (x ∘ ρ) * f x)]
  change _ = ∫ x, ((fun z : Fin n → ℝ => F (z ∘ ρ) * f z) ∘ goeAtomMerge ρ) x
    ∂((volume : Measure (Fin k → ℝ)).prod volume)
  rw [integral_prod _ hInt']
  apply integral_congr_ae
  filter_upwards with a
  rw [integral_goeAtomAssignment_eq_free, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [Function.comp_apply, goeAtomMerge_apply]
  have hPin : (fun i => Sum.elim a y (s.symm i)) ∘ ρ = a := by
    funext j
    have h := s.symm_apply_apply (Sum.inl j)
    rw [goeAtomSplit_inl] at h
    exact congrArg (Sum.elim a y) h
  rw [hPin]

end LevyProbe
