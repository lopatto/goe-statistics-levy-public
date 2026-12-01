module

public import EntryLaw.StableEntryTails

/-! Split the original pair array into an independent row and its remaining minor. -/

@[expose] public section
noncomputable section

open MeasureTheory

namespace LevyProbe

/-- Independent copies of the original pair, preserving the permitted dependence
between the two components of each copy. -/
def coupledUpperPairs {α : ℝ} (law : EntryLaw α) (n : ℕ) :
    Measure (UpperIndex n → ℝ × ℝ) :=
  Measure.pi (fun _ : UpperIndex n => law.joint)

instance coupledUpperPairs_isProbabilityMeasure {α : ℝ} (law : EntryLaw α) (n : ℕ) :
    IsProbabilityMeasure (coupledUpperPairs law n) := by
  let _ : IsProbabilityMeasure law.joint := law.probability
  unfold coupledUpperPairs
  infer_instance

/-- The original coupled array gives the scaled undeleted ensemble. -/
theorem map_coupledUpperPairs_deformed {α : ℝ} (law : EntryLaw α) (n : ℕ) :
    (coupledUpperPairs law n).map (fun z i => deformedEntryValue α n (z i)) =
      levySequence law n := by
  let _ : IsProbabilityMeasure law.joint := law.probability
  change (Measure.pi (fun _ : UpperIndex n => law.joint)).map
    (fun z i => deformedEntryValue α n (z i)) =
      Measure.pi (fun _ : UpperIndex n => law.joint.map (deformedEntryValue α n))
  exact Measure.pi_map_pi (fun _ => (measurable_deformedEntryValue α n).aemeasurable)

/-- The same coupled array gives the actual removal ensemble. -/
theorem map_coupledUpperPairs_removed {α : ℝ} (p : RemovalCutoff α) (law : EntryLaw α) (n : ℕ) :
    (coupledUpperPairs law n).map (fun z i => removalEntryValue p n (z i)) =
      removedLawAtCutoff p law n := by
  let _ : IsProbabilityMeasure law.joint := law.probability
  rw [removedLawAtCutoff_eq_pi_map]
  simp_rw [← map_removalEntryValue p law n]
  exact Measure.pi_map_pi (fun _ => (measurable_removalEntryValue p n).aemeasurable)

/-- The upper-triangle entry used for position (i,j) in row i. -/
def rowUpperIndex {n : ℕ} (i j : Fin n) : UpperIndex n :=
  ⟨(min i j, max i j), (min_le_left i j).trans (le_max_left i j)⟩

/-- A unique pair label belongs to row i exactly when either position is i. -/
abbrev IncidentTo {n : ℕ} (i : Fin n) (k : UpperIndex n) : Prop :=
  k.1.1 = i ∨ k.1.2 = i

theorem rowUpperIndex_incident {n : ℕ} (i j : Fin n) : IncidentTo i (rowUpperIndex i j) := by
  rcases le_total i j with h | h
  · exact Or.inl (min_eq_left h)
  · exact Or.inr (max_eq_left h)

/-- Row coordinates are exactly the incident upper-entry labels, counting the
diagonal once. -/
def rowUpperIndexEquiv {n : ℕ} (i : Fin n) : Fin n ≃ {k : UpperIndex n // IncidentTo i k} where
  toFun j := ⟨rowUpperIndex i j, rowUpperIndex_incident i j⟩
  invFun k := if k.1.1.1 = i then k.1.1.2 else k.1.1.1
  left_inv j := by
    by_cases h : i ≤ j
    · simp [rowUpperIndex, min_eq_left h, max_eq_right h]
    · have hj := lt_of_not_ge h
      simp [rowUpperIndex, min_eq_right hj.le, max_eq_left hj.le, hj.ne]
  right_inv k := by
    obtain ⟨⟨⟨a,b⟩, hab⟩, hk⟩ := k
    change a = i ∨ b = i at hk
    rcases hk with ha | hb
    · subst a
      apply Subtype.ext
      apply Subtype.ext
      simp [rowUpperIndex, min_eq_left hab, max_eq_right hab]
    · subst b
      apply Subtype.ext
      apply Subtype.ext
      by_cases h : a = i
      · subst a
        simp [rowUpperIndex]
      · simp [rowUpperIndex, h, min_eq_right hab, max_eq_left hab]

/-- Split any independent upper array into its full row and the active minor.
The diagonal occurs in the row, and each complementary label occurs in the minor. -/
theorem measurePreserving_upperPairs_row_minor {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SigmaFinite μ] {n : ℕ} (i : Fin n) : MeasurePreserving
      (fun x : UpperIndex n → A =>
        ((fun j : Fin n => x (rowUpperIndex i j)),
         (fun k : {k : UpperIndex n // ¬ IncidentTo i k} => x k.1)))
      (Measure.pi (fun _ : UpperIndex n => μ))
      ((Measure.pi (fun _ : Fin n => μ)).prod
        (Measure.pi (fun _ : {k : UpperIndex n // ¬ IncidentTo i k} => μ))) := by
  have hSplit := measurePreserving_piEquivPiSubtypeProd
    (fun _ : UpperIndex n => μ) (IncidentTo i)
  have hRow := measurePreserving_piCongrLeft (fun _ : Fin n => μ)
    (rowUpperIndexEquiv i).symm
  convert (hRow.prod (MeasurePreserving.id _)).comp hSplit using 1
  funext x
  apply Prod.ext
  · funext j
    simp only [Function.comp_apply, Prod.map_fst, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm]
    rfl
  · rfl

/-- The full row, including its diagonal, is independent of every original pair
in the active minor. This exact split also permits conditioning on any measurable
function of that minor. -/
theorem measurePreserving_coupledUpperPairs_row_minor {α : ℝ} (law : EntryLaw α) {n : ℕ}
    (i : Fin n) : MeasurePreserving
      (fun x : UpperIndex n → ℝ × ℝ =>
        ((fun j : Fin n => x (rowUpperIndex i j)),
         (fun k : {k : UpperIndex n // ¬ IncidentTo i k} => x k.1)))
      (coupledUpperPairs law n)
      ((Measure.pi (fun _ : Fin n => law.joint)).prod
        (Measure.pi (fun _ : {k : UpperIndex n // ¬ IncidentTo i k} => law.joint))) := by
  let _ : IsProbabilityMeasure law.joint := law.probability
  exact measurePreserving_upperPairs_row_minor law.joint i

end LevyProbe
