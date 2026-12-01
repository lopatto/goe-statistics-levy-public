module

public import EntryLaw.CategoryLaws

/-! Averaging the conditional comparison over the finite set of matrix labels. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace LevyProbe

/-- `chipsi`: the closed large category determines the Boolean label. -/
def observedLabel {α : ℝ} (p : Cutoffs α) {n : ℕ} (x : UpperEntries n)
    (i : UpperIndex n) : Bool := decide ((n : ℝ) ^ (-p.ρ) ≤ |x i|)

/-- `chipsi`: the observed label is measurable, including on the closed endpoints. -/
theorem measurable_observedLabel {α : ℝ} (p : Cutoffs α) (n : ℕ) :
    Measurable (observedLabel p : UpperEntries n → UpperIndex n → Bool) := by
  apply measurable_pi_iff.mpr
  intro i
  let s : Set (UpperEntries n) := {x | (n : ℝ) ^ (-p.ρ) ≤ |x i|}
  have habs : Measurable (fun x : UpperEntries n => |x i|) :=
    (continuous_abs.comp (continuous_apply i)).measurable
  have hs : MeasurableSet s := measurableSet_le measurable_const habs
  have heq : (fun x : UpperEntries n => observedLabel p x i) =
      fun x => if x ∈ s then true else false := by
    funext x
    by_cases h : (n : ℝ) ^ (-p.ρ) ≤ |x i| <;> simp [observedLabel, s, h]
  rw [heq]
  exact Measurable.ite hs measurable_const measurable_const

/-- `chipsi`: the comparison label classes are the fibers of the actual label. -/
theorem labelClass_eq_fiber {α : ℝ} (p : Cutoffs α) {n : ℕ} (label : UpperIndex n → Bool) :
    labelClass p label = (fun xw : UpperEntries n × UpperEntries n =>
      observedLabel p xw.1) ⁻¹' {label} := by
  ext xw
  simp only [labelClass, mem_ofPred_eq, mem_preimage, mem_singleton_iff, funext_iff,
    observedLabel, Real.rpow_eq_pow]
  exact forall_congr' fun _ => eq_comm

/-- `gvcompare`: finite label averaging exactly recovers the unconditioned
product. Labels of mass zero contribute zero. -/
theorem sum_labelClass_mass_smul_conditionalLabelLaw {α : ℝ} (p : Cutoffs α)
    (law : EntryLaw α) (n : ℕ) :
    (∑ label : UpperIndex n → Bool,
      jointWithGOE law n (labelClass p label) • conditionalLabelLaw p law label) =
        jointWithGOE law n := by
  classical
  simp only [conditionalLabelLaw, labelClass_eq_fiber]
  exact sum_meas_smul_cond_fiber ((measurable_observedLabel p n).comp measurable_fst)
    (jointWithGOE law n)

/-- `gvcompare`: exact conditional averaging for any integrable real test. -/
theorem integral_eq_sum_labelClass_mass_mul_conditional {α : ℝ} (p : Cutoffs α)
    (law : EntryLaw α) (n : ℕ) {f : UpperEntries n × UpperEntries n → ℝ}
    (hf : Integrable f (jointWithGOE law n)) :
    (∫ xw, f xw ∂(jointWithGOE law n)) = ∑ label : UpperIndex n → Bool,
      (jointWithGOE law n).real (labelClass p label) *
        ∫ xw, f xw ∂(conditionalLabelLaw p law label) := by
  classical
  conv_lhs => rw [← sum_labelClass_mass_smul_conditionalLabelLaw p law n]
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure, smul_eq_mul, Measure.real]
  · intro label _
    have hs : MeasurableSet (labelClass p label) := by
      rw [labelClass_eq_fiber]
      exact ((measurable_observedLabel p n).comp measurable_fst) (measurableSet_singleton _)
    change Integrable f (jointWithGOE law n (labelClass p label) •
      cond (jointWithGOE law n) (labelClass p label))
    rw [measure_smul_cond_eq_restrict _ hs]
    exact hf.restrict

end LevyProbe
