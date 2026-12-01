module

public import Local.ActiveCavity
public import Local.RemovalCavityComparison
public import Local.PowerRegularity

/-! Actual Schur denominators and the simultaneous good events used in the bulk law. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- `sitisi`: the removed-row diagonal cavity sum after a specified deletion. -/
def activeRemovedCavitySum {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (x : UpperIndex n → ℝ × ℝ) (I : Finset (Fin n)) (i : Fin n) (E η : ℝ) : ℂ :=
  activeDiagonalQuadratic (removedFromPairs p x) (insert i I) E η
    (activePivotRow (removedFromPairs p x) I i)

/-- `sitisi`: substitute the pure stable row in the diagonal form of the same minor. -/
def activeStableCavitySum {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (x : UpperIndex n → ℝ × ℝ) (I : Finset (Fin n)) (i : Fin n) (E η : ℝ) : ℂ :=
  activeDiagonalQuadratic (removedFromPairs p x) (insert i I) E η
    (fun j => stableEntryValue α n (x (rowUpperIndex i j)))

/-- `diagonal`, `replacedenom`: multiply the Schur denominator by `-I` so that
a lower imaginary-part bound becomes a lower real-part bound. -/
def cavityDenominator (E η : ℝ) (S : ℂ) : ℂ :=
  -Complex.I * (((E : ℂ) + (η : ℂ)*Complex.I) + S)

theorem cavityDenominator_re_eq (E η : ℝ) (S : ℂ) :
    (cavityDenominator E η S).re = η + S.im := by
  simp [cavityDenominator, Complex.mul_re, Complex.mul_im, Complex.add_im]

theorem norm_cavityDenominator_sub_eq (E η : ℝ) (S T : ℂ) :
    ‖cavityDenominator E η S - cavityDenominator E η T‖ = ‖S-T‖ := by
  unfold cavityDenominator
  rw [← mul_sub, add_sub_add_left_eq_sub, norm_mul, norm_neg, Complex.norm_I, one_mul]

private theorem measurable_paired_active_resolventEntry {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (I : Finset (Fin n)) (j k : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    Measurable fun x : UpperIndex n → ℝ × ℝ =>
      resolventEntry (zeroSites (removedFromPairs p x) I) j k E η :=
  (continuous_resolventEntry j k E η hη).measurable.comp
    ((measurable_zeroSites I).comp (measurable_removedFromPairs p n))

private theorem measurable_paired_removed_entry {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (i j : Fin n) :
    Measurable fun x : UpperIndex n → ℝ × ℝ => symmetricFill (removedFromPairs p x) i j :=
  (measurable_removalEntryValue p n).comp (measurable_pi_apply (rowUpperIndex i j))

theorem measurable_activeRemovedCavitySum {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (I : Finset (Fin n)) (i : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    Measurable fun x : UpperIndex n → ℝ × ℝ => activeRemovedCavitySum p x I i E η := by
  unfold activeRemovedCavitySum activeDiagonalQuadratic activePivotRow diagonalResolvent
  exact Finset.measurable_fun_sum _ fun j _ =>
    ((measurable_paired_removed_entry p i j.val).pow_const 2).smul
      (measurable_paired_active_resolventEntry p (insert i I) j.val j.val E η hη)

theorem measurable_activeStableCavitySum {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (I : Finset (Fin n)) (i : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    Measurable fun x : UpperIndex n → ℝ × ℝ => activeStableCavitySum p x I i E η := by
  unfold activeStableCavitySum activeDiagonalQuadratic diagonalResolvent
  exact Finset.measurable_fun_sum _ fun j _ =>
    (((measurable_stableEntryValue α n).comp (measurable_pi_apply (rowUpperIndex i j.val))).pow_const 2).smul
      (measurable_paired_active_resolventEntry p (insert i I) j.val j.val E η hη)

theorem measurable_paired_activePivotError {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (I : Finset (Fin n)) (i : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    Measurable fun x : UpperIndex n → ℝ × ℝ =>
      activePivotError (removedFromPairs p x) I i E η := by
  unfold activePivotError activeOffDiagonalQuadratic activePivotRow
  exact (Complex.continuous_ofReal.measurable.comp (measurable_paired_removed_entry p i i)).sub
    (measurable_offDiagonalQuadratic_comp _ _
      (fun j k => measurable_paired_active_resolventEntry p (insert i I) j.val k.val E η hη)
      (fun j => measurable_paired_removed_entry p i j.val))

/-- `siitiisiievent`: all three lower bounds for a specified pivot and deletion set. -/
def cavityDenominatorsGood {α : ℝ} (p : RemovalCutoff α) {n : ℕ} (I : Finset (Fin n))
    (i : Fin n) (E η ℓ : ℝ) : Set (UpperIndex n → ℝ × ℝ) :=
  {x | ℓ ≤ (cavityDenominator E η (activeRemovedCavitySum p x I i E η)).re ∧
    ℓ ≤ (cavityDenominator E η (activeStableCavitySum p x I i E η)).re ∧
    ℓ ≤ (cavityDenominator E η (activeRemovedCavitySum p x I i E η -
      activePivotError (removedFromPairs p x) I i E η)).re}

theorem measurableSet_cavityDenominatorsGood {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (I : Finset (Fin n)) (i : Fin n) (E η ℓ : ℝ) (hη : η ≠ 0) :
    MeasurableSet (cavityDenominatorsGood p I i E η ℓ) := by
  have hS := measurable_activeRemovedCavitySum p I i E η hη
  have hZ := measurable_activeStableCavitySum p I i E η hη
  have hT := measurable_paired_activePivotError p I i E η hη
  have hRe (f : (UpperIndex n → ℝ × ℝ) → ℂ) (hf : Measurable f) :
      MeasurableSet {x | ℓ ≤ (cavityDenominator E η (f x)).re} := by
    simp_rw [cavityDenominator_re_eq]
    exact measurableSet_le measurable_const ((Complex.continuous_im.measurable.comp hf).const_add η)
  exact (hRe _ hS).inter ((hRe _ hZ).inter (hRe _ (hS.sub hT)))

theorem mem_cavityDenominatorsGood_of_height {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (x : UpperIndex n → ℝ × ℝ) (I : Finset (Fin n)) (i : Fin n) (E η ℓ : ℝ)
    (hη : 0 < η) (hℓ : ℓ ≤ η) : x ∈ cavityDenominatorsGood p I i E η ℓ := by
  have hS := activeDiagonalQuadratic_im_nonneg (removedFromPairs p x) (insert i I) E η hη
    (activePivotRow (removedFromPairs p x) I i)
  have hZ := activeDiagonalQuadratic_im_nonneg (removedFromPairs p x) (insert i I) E η hη
    (fun j => stableEntryValue α n (x (rowUpperIndex i j)))
  have hT := activePivot_denominator_im_nonneg (removedFromPairs p x) I i E η hη
  refine ⟨?_, ?_, ?_⟩ <;> rw [cavityDenominator_re_eq]
  · exact hℓ.trans (le_add_of_nonneg_right hS)
  · exact hℓ.trans (le_add_of_nonneg_right hZ)
  · exact hℓ.trans (le_add_of_nonneg_right hT)

/-- `siitiisiievent2`: intersect the three denominator events over all active pivots
and all deletion sets of a specified size. -/
def cavityDenominatorLevelGood {α : ℝ} (p : RemovalCutoff α) {n : ℕ} (u : ℕ)
    (E η ℓ : ℝ) : Set (UpperIndex n → ℝ × ℝ) :=
  ⋂ I : {S : Finset (Fin n) // S.card = u}, ⋂ i : ActiveSites I.val,
    cavityDenominatorsGood p I.val i E η ℓ

theorem measurableSet_cavityDenominatorLevelGood {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (u : ℕ) (E η ℓ : ℝ) (hη : η ≠ 0) :
    MeasurableSet (cavityDenominatorLevelGood p (n := n) u E η ℓ) :=
  MeasurableSet.iInter fun I => MeasurableSet.iInter fun i =>
    measurableSet_cavityDenominatorsGood p I.val i E η ℓ hη

theorem cavityDenominatorLevelGood_eq_univ_of_height {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (u : ℕ) (E η ℓ : ℝ) (hη : 0 < η) (hℓ : ℓ ≤ η) :
    cavityDenominatorLevelGood p (n := n) u E η ℓ = Set.univ := by
  apply eq_univ_of_forall
  intro x
  exact Set.mem_iInter.mpr fun I => Set.mem_iInter.mpr fun i =>
    mem_cavityDenominatorsGood_of_height p x I.val i E η ℓ hη hℓ

private theorem activeDiagonalQuadratic_emptyPivot_eq {n : ℕ} (x : UpperEntries n)
    (i : Fin n) (E η : ℝ) (hη : η ≠ 0) (v : Fin n → ℝ) :
    activeDiagonalQuadratic x (insert i ∅) E η (fun j => v j) =
      ∑ j : {a : Fin n // a ≠ i}, (v j)^2 • minorResolvent x i E η j j := by
  let e : ActiveSites (insert i ∅) ≃ {a : Fin n // a ≠ i} :=
    Equiv.subtypeEquivRight (fun a => by simp)
  let f (j : {a : Fin n // a ≠ i}) := (v j)^2 • minorResolvent x i E η j j
  rw [← e.sum_comp f]
  unfold activeDiagonalQuadratic
  apply Finset.sum_congr rfl
  intro j _
  change (v j)^2 • diagonalResolvent (zeroSites x (insert i ∅)) j E η = f (e j)
  rw [show zeroSites x (insert i ∅) = zeroSites x {i} by simp]
  unfold f
  rw [minorResolvent_apply_eq_padded x i (e j) (e j) E η hη]
  rfl

theorem activeRemovedCavitySum_empty_eq {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (x : UpperIndex n → ℝ × ℝ) (i : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    activeRemovedCavitySum p x ∅ i E η = diagonalCavitySum (removedFromPairs p x) i E η :=
  activeDiagonalQuadratic_emptyPivot_eq (removedFromPairs p x) i E η hη
    (fun j => symmetricFill (removedFromPairs p x) i j)

theorem activeStableCavitySum_empty_eq {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (x : UpperIndex n → ℝ × ℝ) (i : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    activeStableCavitySum p x ∅ i E η = stableDiagonalCavitySum p x i E η :=
  activeDiagonalQuadratic_emptyPivot_eq (removedFromPairs p x) i E η hη
    (fun j => stableEntryValue α n (x (rowUpperIndex i j)))

theorem activePivotError_empty_eq {n : ℕ} (x : UpperEntries n)
    (i : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    activePivotError x ∅ i E η = singleSiteCavityError x i E η := by
  have h := activePivotResolvent_eq_cavity_reciprocal x ∅ (i := i) (by simp) E η hη
  have hDiag : activeDiagonalQuadratic x (insert i ∅) E η (activePivotRow x ∅ i) =
      diagonalCavitySum x i E η :=
    activeDiagonalQuadratic_emptyPivot_eq x i E η hη (fun j => symmetricFill x i j)
  rw [zeroSites_empty, hDiag] at h
  have h' := diagonalResolvent_eq_cavity_reciprocal x i E η hη
  have hEq := congrArg Inv.inv (h.symm.trans h')
  simp only [inv_inv] at hEq
  change activePivotError x ∅ i E η - _ - diagonalCavitySum x i E η =
    singleSiteCavityError x i E η - _ - diagonalCavitySum x i E η at hEq
  have hEq' := congrArg (fun w : ℂ => w + diagonalCavitySum x i E η +
    ((E : ℂ) + (η : ℂ)*Complex.I)) hEq
  simpa only [sub_add_cancel] using hEq'

end LevyProbe
