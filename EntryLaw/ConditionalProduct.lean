module

public import EntryLaw.CategoryLaws

/-! Conditional independence after fixing a label and one further entry category. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace LevyProbe

/-- `hsumabc`: conditioning on a rectangle with unrestricted second component
preserves that component and its independence. -/
theorem cond_prod_set_prod_univ {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    (μ : Measure Ω) [SFinite μ] (ν : Measure W) [IsProbabilityMeasure ν] (s : Set Ω) :
    cond (μ.prod ν) (s ×ˢ Set.univ) = (cond μ s).prod ν := by
  unfold ProbabilityTheory.cond
  rw [Measure.prod_prod, measure_univ, mul_one, ← Measure.restrict_prod_eq_prod_univ,
    ← Measure.prod_smul_left]

/-- `hsumabc`: in a product law, conditioning on one coordinate changes only that
coordinate. This is the extra conditioning by the inner Boolean at a fixed site. -/
theorem cond_pi_eval_eq_pi_update {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (μ : ι → Measure Ω) [∀ j, IsProbabilityMeasure (μ j)] (i : ι)
    (s : Set Ω) (hs : MeasurableSet s) (hpos : μ i s ≠ 0) :
    cond (Measure.pi μ) {x | x i ∈ s} =
      Measure.pi (Function.update μ i (cond (μ i) s)) := by
  let t : ι → Set Ω := Function.update (fun _ => Set.univ) i s
  have ht (j : ι) : MeasurableSet (t j) := by
    by_cases h : j = i
    · simpa [t, h] using hs
    · simp [t, Function.update_of_ne h]
  have hpos' (j : ι) : μ j (t j) ≠ 0 := by
    by_cases h : j = i
    · simpa [t, h] using hpos
    · simp [t, Function.update_of_ne h]
  have hset : {x : ι → Ω | x i ∈ s} = Set.univ.pi t := by
    ext x
    simp only [mem_ofPred_eq, mem_univ_pi]
    constructor
    · intro hx j
      by_cases h : j = i
      · simpa [t, h] using hx
      · simp [t, Function.update_of_ne h]
    · intro hx
      simpa [t] using hx i
  rw [hset, cond_pi_eq_pi_cond μ t ht hpos']
  congr 1
  funext j
  by_cases h : j = i
  · simp [t, h]
  · simp [t, Function.update_of_ne h]

/-- `hsumabc`, `2l1l2independentabc`: under a fixed matrix label, conditioning on
one further entry event changes only that entry and preserves the GOE factor. -/
theorem conditionalLabelLaw_cond_eval_eq {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (label : UpperIndex n → Bool) (i : UpperIndex n) (s : Set ℝ)
    (hs : MeasurableSet s)
    (hpos : ∀ j, scaledEntryLaw law n (labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label j)) ≠ 0)
    (hpos' : cond (scaledEntryLaw law n) (labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label i)) s ≠ 0) :
    let μ := fun j : UpperIndex n =>
      cond (scaledEntryLaw law n) (labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label j))
    cond (conditionalLabelLaw p law label) {xw | xw.1 i ∈ s} =
      (Measure.pi (Function.update μ i (cond (μ i) s))).prod (goe n) := by
  classical
  let μ := fun j : UpperIndex n =>
    cond (scaledEntryLaw law n) (labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label j))
  let _ : ∀ j, IsProbabilityMeasure (μ j) := fun j => cond_isProbabilityMeasure (hpos j)
  have hset : {xw : UpperEntries n × UpperEntries n | xw.1 i ∈ s} =
      ({x : UpperEntries n | x i ∈ s} ×ˢ Set.univ) := by ext; simp
  change cond (conditionalLabelLaw p law label) _ =
    (Measure.pi (Function.update μ i (cond (μ i) s))).prod (goe n)
  rw [conditionalLabelLaw_eq_pi_prod p law label hpos, hset, cond_prod_set_prod_univ]
  exact congrArg (fun m => Measure.prod m (goe n)) (cond_pi_eval_eq_pi_update μ i s hs hpos')

/-- `hsumabc`: the marginal of a fixed conditional entry is exactly the
one-dimensional conditional law, including the two boundary conventions. -/
theorem map_eval_conditionalLabelLaw {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (label : UpperIndex n → Bool) (i : UpperIndex n)
    (hpos : ∀ j, scaledEntryLaw law n (labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label j)) ≠ 0) :
    (conditionalLabelLaw p law label).map (fun xw => xw.1 i) =
      cond (scaledEntryLaw law n) (labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label i)) := by
  let μ := fun j : UpperIndex n =>
    cond (scaledEntryLaw law n) (labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label j))
  let _ : ∀ j, IsProbabilityMeasure (μ j) := fun j => cond_isProbabilityMeasure (hpos j)
  rw [conditionalLabelLaw_eq_pi_prod p law label hpos]
  change ((Measure.pi μ).prod (goe n)).map ((Function.eval i) ∘ Prod.fst) = μ i
  rw [← Measure.map_map (measurable_pi_apply i) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]
  exact (measurePreserving_eval μ i).map_eq

/-- `hsumabc`: positive joint label mass makes every defining entry mass nonzero. -/
theorem labelEntrySet_ne_zero_of_label_pos {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (label : UpperIndex n → Bool)
    (hpos : 0 < jointWithGOE law n (labelClass p label)) (i : UpperIndex n) :
    scaledEntryLaw law n (labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label i)) ≠ 0 := by
  rw [jointWithGOE_labelClass_apply p law label] at hpos
  exact (Finset.prod_ne_zero_iff.mp hpos.ne') i (Finset.mem_univ i)

/-- `hsumabc`: conditioning on a preimage commutes with the measurable pushforward. -/
theorem map_cond_preimage_eq {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    (μ : Measure Ω) {f : Ω → W} (hf : Measurable f) {s : Set W} (hs : MeasurableSet s) :
    (cond μ (f ⁻¹' s)).map f = cond (μ.map f) s := by
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul _ hf.aemeasurable, ← Measure.restrict_map hf hs, Measure.map_apply hf hs]

/-- `hsumabc`: integrate at a selected site with its exact conditional marginal. -/
theorem integral_conditionalLabelLaw_eval {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (label : UpperIndex n → Bool) (i : UpperIndex n)
    (hpos : 0 < jointWithGOE law n (labelClass p label)) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ xw, f (xw.1 i) ∂(conditionalLabelLaw p law label)) =
      ∫ x, f x ∂(cond (scaledEntryLaw law n) (labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label i))) := by
  rw [← map_eval_conditionalLabelLaw p law label i (labelEntrySet_ne_zero_of_label_pos p law label hpos)]
  exact (integral_map ((measurable_pi_apply i).comp measurable_fst).aemeasurable
    hf.aestronglyMeasurable).symm

/-- `hsumabc`: integrate at a selected site after an additional one-site condition. -/
theorem integral_conditionalLabelLaw_cond_eval {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (label : UpperIndex n → Bool) (i : UpperIndex n)
    (hpos : 0 < jointWithGOE law n (labelClass p label)) {s : Set ℝ} (hs : MeasurableSet s)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ xw, f (xw.1 i) ∂(cond (conditionalLabelLaw p law label) {xw | xw.1 i ∈ s})) =
      ∫ x, f x ∂(cond (cond (scaledEntryLaw law n)
        (labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label i))) s) := by
  have heval : Measurable (fun xw : UpperEntries n × UpperEntries n => xw.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  rw [← map_eval_conditionalLabelLaw p law label i
    (labelEntrySet_ne_zero_of_label_pos p law label hpos), ← map_cond_preimage_eq _ heval hs]
  exact (integral_map heval.aemeasurable hf.aestronglyMeasurable).symm

end LevyProbe
