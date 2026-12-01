module

public import EntryLaw.LabelLaw

/-! Exact category mixtures and centeredness of the truncated conditional laws. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace LevyProbe

/-- `chipsi`: the middle category is measurable. -/
theorem measurableSet_middleCutoff (s R : ℝ) : MeasurableSet (middleCutoff s R) := by
  have habs : Measurable (fun x : ℝ => |x|) := by fun_prop
  exact (measurableSet_le measurable_const habs).inter (measurableSet_lt habs measurable_const)

/-- `chipsi`: a weighted conditional measure is the restriction to its event. -/
theorem measure_smul_cond_eq_restrict {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    μ s • cond μ s = μ.restrict s := by
  ext t ht
  rw [smul_apply, smul_eq_mul, mul_comm, cond_mul_eq_inter hs,
    Measure.restrict_apply ht, Set.inter_comm]

/-- `chipsi`: the entry law is the mixture from the large-entry Boolean. -/
theorem measure_eq_binary_cond_mixture {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    μ = μ s • cond μ s + μ sᶜ • cond μ sᶜ := by
  rw [measure_smul_cond_eq_restrict μ hs, measure_smul_cond_eq_restrict μ hs.compl]
  rw [← Measure.restrict_union disjoint_compl_right hs.compl, union_compl_self, Measure.restrict_univ]

/-- `chipsi`: given a zero large-entry label, the inner Boolean has the conditional
middle probability. The two selections reconstruct the exact below-cutoff law. -/
theorem cond_belowCutoff_eq_mixture {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s R : ℝ} (hsR : s ≤ R) :
    cond μ (belowCutoff R) =
      (cond μ (belowCutoff R) (belowCutoff s)) • cond μ (belowCutoff s) +
        (cond μ (belowCutoff R) (middleCutoff s R)) • cond μ (middleCutoff s R) := by
  have hsmall : belowCutoff s ⊆ belowCutoff R := fun x hx => (mem_belowCutoff.mp hx).trans_le hsR
  have hmiddle : middleCutoff s R ⊆ belowCutoff R := fun _ hx => hx.2
  have hdisj : Disjoint (belowCutoff s) (middleCutoff s R) := by
    exact disjoint_left.mpr fun _ hx hs => not_lt_of_ge hs.1 (mem_belowCutoff.mp hx)
  have hunion : belowCutoff s ∪ middleCutoff s R = belowCutoff R := by
    ext x
    constructor
    · exact fun hx => hx.elim (fun h => hsmall h) (fun h => hmiddle h)
    · intro hx
      by_cases h : |x| < s
      · exact Or.inl h
      · exact Or.inr ⟨le_of_not_gt h, hx⟩
  rw [cond_apply (measurableSet_belowCutoff R), cond_apply (measurableSet_belowCutoff R),
    Set.inter_eq_right.mpr hsmall, Set.inter_eq_right.mpr hmiddle]
  rw [mul_smul, mul_smul, measure_smul_cond_eq_restrict μ (measurableSet_belowCutoff s),
    measure_smul_cond_eq_restrict μ (measurableSet_middleCutoff s R), ← smul_add,
    ← Measure.restrict_union hdisj (measurableSet_middleCutoff s R), hunion]
  rfl

/-- `hsumabc`: the mass of a fixed label is the product of the entry-label masses. -/
theorem jointWithGOE_labelClass_apply {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    (label : UpperIndex n → Bool) :
    jointWithGOE law n (labelClass p label) =
      ∏ i, scaledEntryLaw law n (labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label i)) := by
  rw [jointWithGOE, labelClass_eq_rectangle, Measure.prod_prod, measure_univ, mul_one,
    levySequence, Measure.pi_pi]

/-- `hsumabc`: all labels have positive probability once the entries have positive
large and below-large categories. -/
theorem eventually_jointWithGOE_labelClass_pos {α : ℝ} (hα : 0 < α)
    (p : Cutoffs α) (law : EntryLaw α) :
    ∀ᶠ n : ℕ in atTop, ∀ label : UpperIndex n → Bool,
      0 < jointWithGOE law n (labelClass p label) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_scaledEntryLaw_category_pos hα p law]
    with n hn hcat
  intro label
  rw [jointWithGOE_labelClass_apply]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hsR : (n : ℝ) ^ (-p.ν) ≤ (n : ℝ) ^ (-p.ρ) :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by linarith [p.ρ_lt_ν])
  have hsmall : 0 < scaledEntryLaw law n (belowCutoff ((n : ℝ) ^ (-p.ρ))) :=
    hcat.1.trans_le (measure_mono fun x hx => (mem_belowCutoff.mp hx).trans_le hsR)
  cases label i
  · simpa only [labelEntrySet, Bool.false_eq_true, ite_false] using hsmall.ne'
  · simpa only [labelEntrySet, ite_true] using hcat.2.2.ne'

/-- `momentassumption`: the scaled sum law is invariant under sign reversal. -/
theorem scaledEntryLaw_map_neg {α : ℝ} (law : EntryLaw α) (n : ℕ) :
    (scaledEntryLaw law n).map Neg.neg = scaledEntryLaw law n := by
  let f (y : ℝ) : ℝ := Real.rpow n (-1 / α) * y
  let g (z : ℝ × ℝ) : ℝ := z.1 + z.2
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hscaled : scaledEntryLaw law n = (law.joint.map g).map f := by
    rw [Measure.map_map hf hg]
    rfl
  rw [hscaled, Measure.map_map measurable_neg hf, Measure.map_map (measurable_neg.comp hf) hg]
  calc
    _ = law.joint.map (f ∘ (Neg.neg ∘ g)) := by
      congr 1
      funext z
      simp [f]
    _ = (law.joint.map (Neg.neg ∘ g)).map f :=
      (Measure.map_map hf (measurable_neg.comp hg)).symm
    _ = (law.joint.map g).map f := by
      congr 1
      exact law.symmetricSum

/-- `chipsi`: conditioning a symmetric measure on a symmetric set preserves symmetry. -/
theorem cond_map_neg_eq_of_symmetric {μ : Measure ℝ} (hμ : μ.map Neg.neg = μ)
    {s : Set ℝ} (hs : MeasurableSet s) (hsneg : Neg.neg ⁻¹' s = s) :
    (cond μ s).map Neg.neg = cond μ s := by
  have hres := Measure.restrict_map (μ := μ) measurable_neg hs
  rw [hsneg, hμ] at hres
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul _ measurable_neg.aemeasurable, ← hres]

/-- `l:vanish`: the mean of a measurable odd real function is zero under a
sign-invariant measure. -/
theorem integral_eq_zero_of_map_neg {μ : Measure ℝ} (hμ : μ.map Neg.neg = μ)
    {f : ℝ → ℝ} (hf : Measurable f) (hodd : ∀ x, f (-x) = -f x) :
    (∫ x, f x ∂μ) = 0 := by
  have h := integral_map (μ := μ) measurable_neg.aemeasurable hf.aestronglyMeasurable
  rw [hμ] at h
  simp_rw [hodd, integral_neg] at h
  linarith

/-- `l:vanish`: the gated small variable under the below-large law is centered. -/
theorem integral_cond_below_smallPart_zero {α : ℝ} (law : EntryLaw α) (n : ℕ) (s R : ℝ) :
    (∫ x, smallPart s x ∂(cond (scaledEntryLaw law n) (belowCutoff R))) = 0 := by
  have hsym := cond_map_neg_eq_of_symmetric (scaledEntryLaw_map_neg law n)
    (measurableSet_belowCutoff R) (by ext x; simp [abs_neg])
  apply integral_eq_zero_of_map_neg hsym
  · unfold smallPart
    exact Measurable.ite (measurableSet_belowCutoff s) measurable_id measurable_const
  · intro x
    by_cases h : |x| < s <;> simp [smallPart, abs_neg, h]

/-- `l:vanish`: the gated middle variable under the below-large law is centered. -/
theorem integral_cond_below_middlePart_zero {α : ℝ} (law : EntryLaw α) (n : ℕ) (s R : ℝ) :
    (∫ x, middlePart s x ∂(cond (scaledEntryLaw law n) (belowCutoff R))) = 0 := by
  have hsym := cond_map_neg_eq_of_symmetric (scaledEntryLaw_map_neg law n)
    (measurableSet_belowCutoff R) (by ext x; simp [abs_neg])
  apply integral_eq_zero_of_map_neg hsym
  · unfold middlePart
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const
  · intro x
    by_cases h : s ≤ |x| <;> simp [middlePart, abs_neg, h]

end LevyProbe
