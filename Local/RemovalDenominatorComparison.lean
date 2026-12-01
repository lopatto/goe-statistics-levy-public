module

public import Local.SchurDenominators
public import Local.InversePowerExpectation

/-! Compare the single-site Schur denominator with its removed and stable diagonal approximations. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- `diagonal`: the single-site denominator with only the removed diagonal cavity sum. -/
def removedDiagonalDenominator {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (x : UpperIndex n → ℝ × ℝ) (i : Fin n) (E η : ℝ) : ℂ :=
  cavityDenominator E η (activeRemovedCavitySum p.toRemovalCutoff x ∅ i E η)

/-- `replacedenom`: use the stable row for the same minor. -/
def stableDiagonalDenominator {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (x : UpperIndex n → ℝ × ℝ) (i : Fin n) (E η : ℝ) : ℂ :=
  cavityDenominator E η (activeStableCavitySum p.toRemovalCutoff x ∅ i E η)

/-- `diagonal`: the full rotated Schur denominator, including the pivot error. -/
def removedFullDenominator {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (x : UpperIndex n → ℝ × ℝ) (i : Fin n) (E η : ℝ) : ℂ :=
  cavityDenominator E η (activeRemovedCavitySum p.toRemovalCutoff x ∅ i E η -
    activePivotError (removedFromPairs p.toRemovalCutoff x) ∅ i E η)

private theorem measurable_cavityDenominator_comp {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → ℂ} (hF : Measurable F) (E η : ℝ) :
    Measurable (fun x => cavityDenominator E η (F x)) := by
  unfold cavityDenominator
  exact measurable_const.mul (measurable_const.add hF)

private theorem measurable_removedDiagonalDenominator {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (i : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    Measurable (fun x : UpperIndex n → ℝ × ℝ => removedDiagonalDenominator p x i E η) :=
  measurable_cavityDenominator_comp (measurable_activeRemovedCavitySum p.toRemovalCutoff ∅ i E η hη) E η

private theorem measurable_stableDiagonalDenominator {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (i : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    Measurable (fun x : UpperIndex n → ℝ × ℝ => stableDiagonalDenominator p x i E η) :=
  measurable_cavityDenominator_comp (measurable_activeStableCavitySum p.toRemovalCutoff ∅ i E η hη) E η

private theorem measurable_removedFullDenominator {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (i : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    Measurable (fun x : UpperIndex n → ℝ × ℝ => removedFullDenominator p x i E η) :=
  measurable_cavityDenominator_comp ((measurable_activeRemovedCavitySum p.toRemovalCutoff ∅ i E η hη).sub
    (measurable_paired_activePivotError p.toRemovalCutoff ∅ i E η hη)) E η

private theorem removedDenominator_height_bounds {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (x : UpperIndex n → ℝ × ℝ) (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    η ≤ (removedDiagonalDenominator p x i E η).re ∧
      η ≤ (stableDiagonalDenominator p x i E η).re ∧ η ≤ (removedFullDenominator p x i E η).re :=
  mem_cavityDenominatorsGood_of_height p.toRemovalCutoff x ∅ i E η η hη le_rfl

private theorem removedDenominator_good_bounds {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (x : UpperIndex n → ℝ × ℝ) (i : Fin n) (E η ℓ : ℝ)
    (h : x ∈ cavityDenominatorLevelGood p.toRemovalCutoff (n := n) 0 E η ℓ) :
    ℓ ≤ (removedDiagonalDenominator p x i E η).re ∧
      ℓ ≤ (stableDiagonalDenominator p x i E η).re ∧ ℓ ≤ (removedFullDenominator p x i E η).re := by
  exact (Set.mem_iInter.mp (Set.mem_iInter.mp h ⟨∅, by simp⟩)) ⟨i,by simp⟩

/-- `gii1`: the rotated diagonal resolvent is the inverse of the full rotated denominator. -/
theorem neg_I_mul_diagonalResolvent_eq_inv_removedFullDenominator {α : ℝ}
    (p : Cutoffs α) {n : ℕ} (x : UpperIndex n → ℝ × ℝ) (i : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    -Complex.I * diagonalResolvent (removedFromPairs p.toRemovalCutoff x) i E η =
      (removedFullDenominator p x i E η)⁻¹ := by
  let S := diagonalCavitySum (removedFromPairs p.toRemovalCutoff x) i E η
  let T := singleSiteCavityError (removedFromPairs p.toRemovalCutoff x) i E η
  let z := ((E : ℂ) + (η : ℂ)*Complex.I)
  have hC : removedFullDenominator p x i E η = Complex.I * (T-z-S) := by
    unfold removedFullDenominator cavityDenominator
    rw [activeRemovedCavitySum_empty_eq p.toRemovalCutoff x i E η hη,
      activePivotError_empty_eq (removedFromPairs p.toRemovalCutoff x) i E η hη]
    change -Complex.I*(z+(S-T)) = Complex.I*(T-z-S)
    ring
  rw [hC, diagonalResolvent_eq_cavity_reciprocal _ i E η hη, mul_inv_rev, Complex.inv_I]
  change -Complex.I*(T-z-S)⁻¹ = (T-z-S)⁻¹ * -Complex.I
  ring

/-- `diagonal`: the identity continues to real fractional powers on the physical branch. -/
theorem cpow_neg_I_mul_diagonalResolvent_eq_removedFullDenominator {α : ℝ}
    (p : Cutoffs α) {n : ℕ} (x : UpperIndex n → ℝ × ℝ) (i : Fin n) (E η q : ℝ) (hη : 0 < η) :
    (-Complex.I * diagonalResolvent (removedFromPairs p.toRemovalCutoff x) i E η) ^ (q : ℂ) =
      (removedFullDenominator p x i E η) ^ (-(q : ℝ) : ℂ) := by
  have hP := hη.trans_le (removedDenominator_height_bounds p x i E η hη).2.2
  have harg := Complex.slitPlane_arg_ne_pi (Complex.mem_slitPlane_iff.2 (Or.inl hP))
  rw [neg_I_mul_diagonalResolvent_eq_inv_removedFullDenominator p x i E η hη.ne',
    Complex.inv_cpow _ _ harg, Complex.cpow_neg]

private theorem norm_removedDenominator_sub_stable_eq {α : ℝ}
    (p : Cutoffs α) {n : ℕ} (x : UpperIndex n → ℝ × ℝ) (i : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    ‖removedDiagonalDenominator p x i E η - stableDiagonalDenominator p x i E η‖ =
      ‖diagonalCavitySum (removedFromPairs p.toRemovalCutoff x) i E η - stableDiagonalCavitySum p.toRemovalCutoff x i E η‖ := by
  unfold removedDiagonalDenominator stableDiagonalDenominator
  rw [norm_cavityDenominator_sub_eq, activeRemovedCavitySum_empty_eq p.toRemovalCutoff x i E η hη,
    activeStableCavitySum_empty_eq p.toRemovalCutoff x i E η hη]

private theorem norm_removedFullDenominator_sub_diagonal_eq {α : ℝ}
    (p : Cutoffs α) {n : ℕ} (x : UpperIndex n → ℝ × ℝ) (i : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    ‖removedFullDenominator p x i E η - removedDiagonalDenominator p x i E η‖ =
      ‖singleSiteCavityError (removedFromPairs p.toRemovalCutoff x) i E η‖ := by
  unfold removedFullDenominator removedDiagonalDenominator
  rw [norm_cavityDenominator_sub_eq, show ∀ S T : ℂ, S-T-S = -T by intro S T; ring,
    norm_neg, activePivotError_empty_eq _ i E η hη]

/-- `replacedenom`: bound the diagonal resolvent expectation by the large
denominator cap plus the exceptional measure. -/
theorem integral_norm_removedDiagonalResolvent_le_of_good {α : ℝ} (p : Cutoffs α)
    (law : EntryLaw α) {n : ℕ} (i : Fin n) (E η ℓ : ℝ) (hη : 0 < η) (hℓ : 0 < ℓ) :
    (∫ x, ‖diagonalResolvent x i E η‖ ∂(removedLaw p law n)) ≤
      ℓ⁻¹ + η⁻¹*(coupledUpperPairs law n).real (cavityDenominatorLevelGood p.toRemovalCutoff (n := n) 0 E η ℓ)ᶜ := by
  let P := coupledUpperPairs law n
  let C (x : UpperIndex n → ℝ × ℝ) := removedFullDenominator p x i E η
  let G := cavityDenominatorLevelGood p.toRemovalCutoff (n := n) 0 E η ℓ
  have hB := integral_norm_cpow_neg_le_good_bad P
    (measurable_removedFullDenominator p i E η hη.ne') (p := 1)
    (by norm_num) hη hℓ (fun x => (removedDenominator_height_bounds p x i E η hη).2.2)
    (measurableSet_cavityDenominatorLevelGood p.toRemovalCutoff (n := n) 0 E η ℓ hη.ne')
    (fun x hx => (removedDenominator_good_bounds p x i E η ℓ hx).2.2)
  have hMap : MeasurePreserving (removedFromPairs p.toRemovalCutoff (n := n)) P (removedLaw p law n) :=
    ⟨measurable_removedFromPairs p.toRemovalCutoff n, map_coupledUpperPairs_removed p.toRemovalCutoff law n⟩
  have hObserve : Measurable (fun y : UpperEntries n => ‖diagonalResolvent y i E η‖) :=
    (continuous_resolventEntry i i E η hη.ne').norm.measurable
  rw [← hMap.map_eq, integral_map hMap.measurable.aemeasurable hObserve.aestronglyMeasurable]
  have hNorm (x : UpperIndex n → ℝ × ℝ) :
      ‖diagonalResolvent (removedFromPairs p.toRemovalCutoff x) i E η‖ = ‖(C x)^(-1 : ℂ)‖ := by
    rw [Complex.cpow_neg_one, ← neg_I_mul_diagonalResolvent_eq_inv_removedFullDenominator p x i E η hη.ne',
      norm_mul, norm_neg, Complex.norm_I, one_mul]
  change (∫ x, ‖diagonalResolvent (removedFromPairs p.toRemovalCutoff x) i E η‖ ∂P) ≤ _
  simp_rw [hNorm]
  simpa only [C, Complex.ofReal_one, Real.rpow_neg_one] using hB

/-- `diagonal`: the exact expectation comparison before inserting the cavity-error scale. -/
theorem norm_removedDiagonalPower_mean_sub_le_of_good {α : ℝ} (p : Cutoffs α)
    (law : EntryLaw α) {n : ℕ} (i : Fin n) (E η ℓ q v : ℝ)
    (hη : 0 < η) (hℓ : 0 < ℓ) (hq : 0 ≤ q) (hv : 0 ≤ v) :
    let P := coupledUpperPairs law n
    let G := cavityDenominatorLevelGood p.toRemovalCutoff (n := n) 0 E η ℓ
    ‖(∫ x, (-Complex.I * diagonalResolvent (removedFromPairs p.toRemovalCutoff x) i E η)^(q : ℂ) ∂P) -
      ∫ x, (removedDiagonalDenominator p x i E η)^(-(q : ℝ) : ℂ) ∂P‖ ≤
      q*ℓ^(-q-1)*v + 2*ℓ^(-q)*P.real {x | v ≤ ‖singleSiteCavityError (removedFromPairs p.toRemovalCutoff x) i E η‖}
        + 2*η^(-q)*P.real Gᶜ := by
  let P := coupledUpperPairs law n
  let A (x : UpperIndex n → ℝ × ℝ) := removedFullDenominator p x i E η
  let B (x : UpperIndex n → ℝ × ℝ) := removedDiagonalDenominator p x i E η
  let G := cavityDenominatorLevelGood p.toRemovalCutoff (n := n) 0 E η ℓ
  have hA : Measurable A := measurable_removedFullDenominator p i E η hη.ne'
  have hB : Measurable B := measurable_removedDiagonalDenominator p i E η hη.ne'
  have hlo (x : UpperIndex n → ℝ × ℝ) := removedDenominator_height_bounds p x i E η hη
  have hGood := measurableSet_cavityDenominatorLevelGood p.toRemovalCutoff (n := n) 0 E η ℓ hη.ne'
  have hiA := integrable_cpow_neg_of_re_ge P hA hq hη (fun x => (hlo x).2.2)
  have hiB := integrable_cpow_neg_of_re_ge P hB hq hη (fun x => (hlo x).1)
  have hBound := integral_norm_cpow_neg_sub_le_good_bad P hA hB hq hη hℓ hv
    (fun x => ⟨(hlo x).2.2,(hlo x).1⟩) hGood (fun x hx => by
      have h := removedDenominator_good_bounds p x i E η ℓ hx
      exact ⟨h.2.2,h.1⟩)
  change ‖(∫ x, (-Complex.I * diagonalResolvent (removedFromPairs p.toRemovalCutoff x) i E η)^(q : ℂ) ∂P) -
    ∫ x, (B x)^(-(q : ℝ) : ℂ) ∂P‖ ≤ _
  simp_rw [cpow_neg_I_mul_diagonalResolvent_eq_removedFullDenominator p _ i E η q hη]
  change ‖(∫ x, (A x)^(-(q : ℝ) : ℂ) ∂P) - ∫ x, (B x)^(-(q : ℝ) : ℂ) ∂P‖ ≤ _
  rw [← integral_sub hiA hiB]
  refine (norm_integral_le_integral_norm _).trans ?_
  have he (x : UpperIndex n → ℝ × ℝ) :
      ‖A x-B x‖ = ‖singleSiteCavityError (removedFromPairs p.toRemovalCutoff x) i E η‖ :=
    norm_removedFullDenominator_sub_diagonal_eq p x i E η hη.ne'
  simpa only [he] using hBound

/-- `replacedenom`: the exact stable substitution of inverse powers before inserting its scale. -/
theorem integral_removedStableDiagonalPower_diff_le_of_good {α : ℝ} (p : Cutoffs α)
    (law : EntryLaw α) {n : ℕ} (i : Fin n) (E η ℓ q v : ℝ)
    (hη : 0 < η) (hℓ : 0 < ℓ) (hq : 0 ≤ q) (hv : 0 ≤ v) :
    let P := coupledUpperPairs law n
    let G := cavityDenominatorLevelGood p.toRemovalCutoff (n := n) 0 E η ℓ
    (∫ x, ‖(removedDiagonalDenominator p x i E η)^(-(q : ℝ) : ℂ) -
      (stableDiagonalDenominator p x i E η)^(-(q : ℝ) : ℂ)‖ ∂P) ≤
      q*ℓ^(-q-1)*v + 2*ℓ^(-q)*P.real {x | v ≤
        ‖diagonalCavitySum (removedFromPairs p.toRemovalCutoff x) i E η - stableDiagonalCavitySum p.toRemovalCutoff x i E η‖}
        + 2*η^(-q)*P.real Gᶜ := by
  let P := coupledUpperPairs law n
  let A (x : UpperIndex n → ℝ × ℝ) := removedDiagonalDenominator p x i E η
  let B (x : UpperIndex n → ℝ × ℝ) := stableDiagonalDenominator p x i E η
  have hA : Measurable A := measurable_removedDiagonalDenominator p i E η hη.ne'
  have hB : Measurable B := measurable_stableDiagonalDenominator p i E η hη.ne'
  have hlo (x : UpperIndex n → ℝ × ℝ) := removedDenominator_height_bounds p x i E η hη
  have hGood := measurableSet_cavityDenominatorLevelGood p.toRemovalCutoff (n := n) 0 E η ℓ hη.ne'
  have hBound := integral_norm_cpow_neg_sub_le_good_bad P hA hB hq hη hℓ hv
    (fun x => ⟨(hlo x).1,(hlo x).2.1⟩) hGood (fun x hx => by
      have h := removedDenominator_good_bounds p x i E η ℓ hx
      exact ⟨h.1,h.2.1⟩)
  have he (x : UpperIndex n → ℝ × ℝ) :
      ‖A x-B x‖ =
        ‖diagonalCavitySum (removedFromPairs p.toRemovalCutoff x) i E η - stableDiagonalCavitySum p.toRemovalCutoff x i E η‖ :=
    norm_removedDenominator_sub_stable_eq p x i E η hη.ne'
  simpa only [he] using hBound

end LevyProbe
