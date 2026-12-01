module

public import EntryLaw.ConditionalProduct

/-! The comparison moments in the actual conditional upper-array measure. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- `hsumabc`: the observed small gate is exactly the removed portion of an entry. -/
theorem smallPart_eq_sub_removed {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (x : UpperEntries n) (i : UpperIndex n) :
    smallPart ((n : ℝ) ^ (-p.ν)) (x i) = x i - removed p x i := by
  by_cases h : |x i| < (n : ℝ) ^ (-p.ν)
  · simp [smallPart, removed, Real.rpow_eq_pow, h, not_le_of_gt h]
  · simp [smallPart, removed, Real.rpow_eq_pow, h, le_of_not_gt h]

/-- `chipsi`: the observed middle component vanishes at or above the outer cutoff. -/
def observedMiddlePart (s R x : ℝ) : ℝ :=
  if |x| < R then middlePart s x else 0

/-- `l:truncatedc`: the actual conditional moment of the observed middle part is
uniform over positive-mass matrix labels. -/
theorem conditionalLabelLaw_middle_rpow_bound {α r : ℝ}
    (hα : 0 < α) (hr : α < r) (p : Cutoffs α) (law : EntryLaw α) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
      ∀ (label : UpperIndex n → Bool) (i : UpperIndex n),
        0 < jointWithGOE law n (labelClass p label) →
        (∫ xw, |observedMiddlePart ((n : ℝ) ^ (-p.ν)) ((n : ℝ) ^ (-p.ρ)) (xw.1 i)| ^ r
          ∂(conditionalLabelLaw p law label)) ≤ C * (n : ℝ) ^ (p.ρ * (α - r) - 1) := by
  obtain ⟨C, hC, N₀, hN₀⟩ := scaledEntryLaw_conditional_abs_rpow_bounds hα hr p law
  refine ⟨C, hC, N₀, ?_⟩
  intro n hn hnpos label i hp
  let μ := scaledEntryLaw law n
  let s := (n : ℝ) ^ (-p.ν)
  let R := (n : ℝ) ^ (-p.ρ)
  have hmiddle : Measurable (middlePart s) := by
    unfold middlePart
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const
  have hobs : Measurable (observedMiddlePart s R) := by
    unfold observedMiddlePart
    exact Measurable.ite (measurableSet_belowCutoff R) hmiddle measurable_const
  have hm : Measurable (fun x => |observedMiddlePart s R x| ^ r) := by fun_prop
  change (∫ xw, |observedMiddlePart s R (xw.1 i)| ^ r ∂(conditionalLabelLaw p law label)) ≤ _
  rw [integral_conditionalLabelLaw_eval p law label i hp hm]
  change (∫ x, |observedMiddlePart s R x| ^ r ∂(cond μ (labelEntrySet R (label i)))) ≤ _
  cases label i
  · simp only [labelEntrySet, Bool.false_eq_true, ite_false]
    have heq : (∫ x, |observedMiddlePart s R x| ^ r ∂(cond μ (belowCutoff R))) =
        ∫ x, |middlePart s x| ^ r ∂(cond μ (belowCutoff R)) := by
      apply integral_congr_ae
      filter_upwards [ae_cond_mem (μ := μ) (measurableSet_belowCutoff R)] with x hx
      simp only [observedMiddlePart, ite_eq_left (mem_belowCutoff.mp hx)]
    rw [heq]
    exact (hN₀ n hn hnpos).2
  · simp only [labelEntrySet, ite_true]
    have heq : (∫ x, |observedMiddlePart s R x| ^ r ∂(cond μ (belowCutoff R)ᶜ)) = 0 := by
      calc
        _ = ∫ _x : ℝ, (0 : ℝ) ∂(cond μ (belowCutoff R)ᶜ) := by
          apply integral_congr_ae
          filter_upwards [ae_cond_mem (μ := μ) (measurableSet_belowCutoff R).compl] with x hx
          have hx' : ¬ |x| < R := hx
          simp [observedMiddlePart, hx', Real.zero_rpow (hα.trans hr).ne']
        _ = 0 := integral_zero _ _
    rw [heq]
    positivity

/-- `terms2estimate`: the observed small-entry variance matches the Gaussian
variance after a zero large-entry label and vanishes after a one label. -/
theorem integral_conditionalLabelLaw_smallPart_sq {α : ℝ}
    (p : Cutoffs α) (law : EntryLaw α) {n : ℕ} (hn : 0 < n)
    (label : UpperIndex n → Bool) (i : UpperIndex n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) :
    (∫ xw, (smallPart ((n : ℝ) ^ (-p.ν)) (xw.1 i)) ^ 2 ∂(conditionalLabelLaw p law label)) =
      if label i then 0 else gaussianTime p law n / n := by
  let μ := scaledEntryLaw law n
  let s := (n : ℝ) ^ (-p.ν)
  let R := (n : ℝ) ^ (-p.ρ)
  have hm : Measurable (smallPart s) := by
    unfold smallPart
    exact Measurable.ite (measurableSet_belowCutoff s) measurable_id measurable_const
  change (∫ xw, (smallPart s (xw.1 i)) ^ 2 ∂(conditionalLabelLaw p law label)) = _
  rw [integral_conditionalLabelLaw_eval p law label i hp (hm.pow_const 2)]
  change (∫ x, (smallPart s x)^2 ∂(cond μ (labelEntrySet R (label i)))) = _
  cases label i
  · simp only [labelEntrySet, Bool.false_eq_true, ite_false]
    exact integral_cond_smallPart_sq p law n hn
  · simp only [labelEntrySet, ite_true]
    have hsR : s ≤ R :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by linarith [p.ρ_lt_ν])
    calc
      _ = ∫ _x : ℝ, (0 : ℝ) ∂(cond μ (belowCutoff R)ᶜ) := by
        apply integral_congr_ae
        filter_upwards [ae_cond_mem (μ := μ) (measurableSet_belowCutoff R).compl] with x hx
        have hx' : ¬ |x| < R := hx
        have hnx : ¬ |x| < s := fun hs => hx' (hs.trans_le hsR)
        simp [smallPart, hnx]
      _ = 0 := integral_zero _ _

/-- `l:truncatedc`: the small-part moment after a fixed label and a fixed
inner category at that site. Outside the small category the part is identically zero. -/
theorem conditionalLabelLaw_cond_small_rpow_bound {α r : ℝ}
    (hα : 0 < α) (hr : α < r) (p : Cutoffs α) (law : EntryLaw α) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
      ∀ (label : UpperIndex n → Bool) (i : UpperIndex n) (χ : Bool),
        0 < jointWithGOE law n (labelClass p label) →
        (∫ xw, |smallPart ((n : ℝ) ^ (-p.ν)) (xw.1 i)| ^ r
          ∂(cond (conditionalLabelLaw p law label)
            {xw | xw.1 i ∈ labelEntrySet ((n : ℝ) ^ (-p.ν)) χ})) ≤
          C * (n : ℝ) ^ (p.ν * (α - r) - 1) := by
  obtain ⟨C, hC, N₀, hN₀⟩ := scaledEntryLaw_conditional_abs_rpow_bounds hα hr p law
  refine ⟨C, hC, N₀, ?_⟩
  intro n hn hnpos label i χ hp
  let μ := scaledEntryLaw law n
  let s := (n : ℝ) ^ (-p.ν)
  let R := (n : ℝ) ^ (-p.ρ)
  let f := fun x => |smallPart s x| ^ r
  have hsmall : Measurable (smallPart s) := by
    unfold smallPart
    exact Measurable.ite (measurableSet_belowCutoff s) measurable_id measurable_const
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hsr : s ≤ R :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hnpos) (by linarith [p.ρ_lt_ν])
  have hsub : belowCutoff s ⊆ belowCutoff R :=
    fun x hx => (mem_belowCutoff.mp hx).trans_le hsr
  have hzero (S : Set ℝ) (hS : MeasurableSet S) (hS' : S ⊆ (belowCutoff s)ᶜ) :
      (∫ x, f x ∂(cond μ S)) ≤ C * (n : ℝ) ^ (p.ν * (α - r) - 1) := by
    have heq : (∫ x, f x ∂(cond μ S)) = 0 := by
      calc
        _ = ∫ _x : ℝ, (0 : ℝ) ∂(cond μ S) := by
          apply integral_congr_ae
          filter_upwards [ae_cond_mem (μ := μ) hS] with x hx
          have hnot : ¬ |x| < s := hS' hx
          simp [f, smallPart, hnot, Real.zero_rpow (hα.trans hr).ne']
        _ = 0 := integral_zero _ _
    rw [heq]
    positivity
  change (∫ xw, f (xw.1 i) ∂(cond (conditionalLabelLaw p law label)
    {xw | xw.1 i ∈ labelEntrySet s χ})) ≤ _
  rw [integral_conditionalLabelLaw_cond_eval p law label i hp (measurableSet_labelEntrySet s χ) hf,
    cond_cond_eq_cond_inter (measurableSet_labelEntrySet R (label i))
      (measurableSet_labelEntrySet s χ)]
  cases label i <;> cases χ <;> simp only [labelEntrySet, Bool.false_eq_true, ite_false, ite_true]
  · rw [Set.inter_eq_right.mpr hsub]
    have heq : (∫ x, f x ∂(cond μ (belowCutoff s))) =
        ∫ x, |x| ^ r ∂(cond μ (belowCutoff s)) := by
      apply integral_congr_ae
      filter_upwards [ae_cond_mem (μ := μ) (measurableSet_belowCutoff s)] with x hx
      simp only [f, smallPart, ite_eq_left (mem_belowCutoff.mp hx)]
    rw [heq]
    exact (hN₀ n hn hnpos).1
  · exact hzero _ ((measurableSet_belowCutoff R).inter (measurableSet_belowCutoff s).compl)
      Set.inter_subset_right
  · exact hzero _ ((measurableSet_belowCutoff R).compl.inter (measurableSet_belowCutoff s))
      (fun _ hx h => hx.1 (hsub h))
  · exact hzero _ ((measurableSet_belowCutoff R).compl.inter (measurableSet_belowCutoff s).compl)
      Set.inter_subset_right

end LevyProbe
