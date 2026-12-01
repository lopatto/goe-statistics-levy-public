module

public import EntryLaw.SmallAlphaQuadratic
public import Local.RemovalCavityComparison
public import Local.ActiveCavity
public import Local.ConditionalProduct

/-! Conditional lower tails for the actual original independent row and removal
minor. The zero pivot covariance lets the unused independent diagonal coordinate
remain in the row product. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Matrix Filter
open scoped MatrixOrder Topology ENNReal

namespace LevyProbe

/-- Retain the active block of a padded imaginary resolvent with a zero pivot row
and column. The padded pivot coordinate has no effect on any quadratic form. -/
def frozenCavityCovariance {n : ℕ} (x : UpperEntries n) (i : Fin n) (E η : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k => if j = i ∨ k = i then 0 else (resolventEntry x j k E η).im

/-- The same covariance for the actual deleted-site minor of a full array. -/
def cavityCovariance {n : ℕ} (x : UpperEntries n) (i : Fin n) (E η : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := frozenCavityCovariance (zeroSites x {i}) i E η

theorem frozenCavityCovariance_posSemidef {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E η : ℝ) (hη : 0 < η) : (frozenCavityCovariance x i E η).PosSemidef := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun j => if j = i then 0 else 1
  have h := (posSemidef_im_resolvent x E η hη).mul_mul_conjTranspose_same D
  have hD : Dᴴ = D := by
    ext j k
    by_cases h : j = k
    · subst k; simp [D, Matrix.conjTranspose_apply]
    · simp [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (fun e => h e.symm)]
  rw [hD] at h
  convert h using 1
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp [frozenCavityCovariance, D, Matrix.diagonal_mul, Matrix.mul_diagonal, hj, hk]

theorem frozenCavityCovariance_diag_le {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E η : ℝ) (hη : 0 < η) (j : Fin n) : frozenCavityCovariance x i E η j j ≤ η⁻¹ := by
  by_cases hj : j = i
  · simp [frozenCavityCovariance, hj, hη.le]
  · simpa only [frozenCavityCovariance, Matrix.of_apply, or_self, ite_eq_right hj, diagonalResolvent] using
      (Complex.im_le_norm (diagonalResolvent x j E η)).trans
      (by simpa only [one_div] using norm_diagonalResolvent_le_inv x j E η hη)

theorem frozenCavityCovariance_sum_sq_le {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E η : ℝ) (hη : 0 < η) :
    (∑ j, ∑ k, (frozenCavityCovariance x i E η j k)^2) ≤ (n : ℝ)/η^2 := by
  have hrow (j : Fin n) : (∑ k, (frozenCavityCovariance x i E η j k)^2) ≤ 1/η^2 := by
    calc
      _ ≤ ∑ k, ‖resolventEntry x j k E η‖^2 := by
        apply Finset.sum_le_sum
        intro k _
        by_cases h : j = i ∨ k = i
        · simp [frozenCavityCovariance,h]
        · rw [show frozenCavityCovariance x i E η j k = (resolventEntry x j k E η).im by
            simp [frozenCavityCovariance,h], ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) _
      _ = (diagonalResolvent x j E η).im/η := resolventEntry_ward x j E η hη.ne'
      _ ≤ (1/η)/η := div_le_div_of_nonneg_right
        ((Complex.im_le_norm _).trans (norm_diagonalResolvent_le_inv x j E η hη)) hη.le
      _ = 1/η^2 := by ring
  calc
    _ ≤ ∑ _j : Fin n, 1/η^2 := Finset.sum_le_sum fun j _ => hrow j
    _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

def coupledFrozenCovariance {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (i : Fin n) (E η : ℝ) (m : {a : UpperIndex n // ¬ IncidentTo i a} → ℝ × ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  frozenCavityCovariance (paddedCavityMinor i (fun a => removalEntryValue p n (m a))) i E η

private theorem coupledFrozenCovariance_eq_cavityCovariance {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (i : Fin n) (E η : ℝ) (x : UpperIndex n → ℝ × ℝ) :
    coupledFrozenCovariance p i E η (fun a => x a) = cavityCovariance (removedFromPairs p x) i E η := by
  have h := paddedCavityMinor_cavitySplit i (removedFromPairs p x)
  change paddedCavityMinor i (fun a => removalEntryValue p n (x a)) = zeroSites (removedFromPairs p x) {i} at h
  simp only [coupledFrozenCovariance, cavityCovariance, h]

theorem measurable_frozenCavityCovariance {n : ℕ} (i : Fin n) (E η : ℝ)
    (hη : 0 < η) : Measurable (fun x : UpperEntries n => frozenCavityCovariance x i E η) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro k
  by_cases h : j = i ∨ k = i
  · simp [frozenCavityCovariance,h]
  · simpa only [frozenCavityCovariance, Matrix.of_apply, ite_eq_right h, Function.comp_def] using
      Complex.continuous_im.measurable.comp (continuous_resolventEntry j k E η hη.ne').measurable

theorem measurable_cavityCovariance {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    Measurable (fun x : UpperEntries n => cavityCovariance x i E η) := by
  have hPad : Measurable (fun x : UpperEntries n => zeroSites x {i}) := by
    apply Measurable.of_eval
    intro a
    by_cases ha : a.1.1 = i ∨ a.1.2 = i
    · simp [zeroSites,ha]
    · simpa [zeroSites,ha] using measurable_pi_apply a
  exact (measurable_frozenCavityCovariance i E η hη).comp hPad

theorem measurable_coupledFrozenCovariance {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (i : Fin n) (E η : ℝ) (hη : 0 < η) : Measurable (coupledFrozenCovariance p i E η) := by
  have hp : Measurable (fun m : {a : UpperIndex n // ¬ IncidentTo i a} → ℝ × ℝ =>
      paddedCavityMinor i (fun a => removalEntryValue p n (m a))) := by
    refine (measurable_paddedCavityMinor i).comp (Measurable.of_eval fun a => ?_)
    exact (measurable_removalEntryValue p n).comp (measurable_pi_apply a)
  exact (measurable_frozenCavityCovariance i E η hη).comp hp


def chosenCavityCovariance {n : ℕ} (full : Bool) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := if full then A else Matrix.diagonal A.diag

/-- Transfer a Gaussian/Laplace lower-tail estimate for each good frozen minor
to the original pair model. The chosen row map is either removal or stable. -/
theorem measureReal_coupled_cavity_tail_of_good {α : ℝ} (p : RemovalCutoff α) (law : EntryLaw α)
    {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η) (full : Bool)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) (s : ℝ) {c e : ℝ} (hc : 0 ≤ c)
    {good : Matrix (Fin n) (Fin n) ℝ → Prop}
    (hGood : MeasurableSet {m : {a : UpperIndex n // ¬ IncidentTo i a} → ℝ × ℝ |
      good (coupledFrozenCovariance p i E η m)})
    (hBadM : MeasurableSet {x : UpperEntries n | ¬good (cavityCovariance x i E η)})
    (hBad : (removedLawAtCutoff p law n).real {x | ¬good (cavityCovariance x i E η)} ≤ e)
    (hRow : ∀ m : {a : UpperIndex n // ¬ IncidentTo i a} → ℝ × ℝ,
      good (coupledFrozenCovariance p i E η m) →
      let A := chosenCavityCovariance full (coupledFrozenCovariance p i E η m)
      (Measure.pi fun _ : Fin n => law.joint.map f).real {v | v ⬝ᵥ (A *ᵥ v) < s} ≤ c) :
    (coupledUpperPairs law n).real {x |
      let A := chosenCavityCovariance full (cavityCovariance (removedFromPairs p x) i E η)
      let v := fun j => f (x (rowUpperIndex i j))
      v ⬝ᵥ (A *ᵥ v) < s} ≤ c+e := by
  let _ : IsProbabilityMeasure law.joint := law.probability
  let _ : IsProbabilityMeasure (law.joint.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  let M := {a : UpperIndex n // ¬ IncidentTo i a} → ℝ × ℝ
  let P := Measure.pi fun _ : Fin n => law.joint.map f
  let Q := Measure.pi fun _ : {a : UpperIndex n // ¬ IncidentTo i a} => law.joint
  let C := coupledFrozenCovariance p i E η
  let G : Set M := {m | good (C m)}
  let F (u : (Fin n → ℝ) × M) := u.1 ⬝ᵥ (chosenCavityCovariance full (C u.2) *ᵥ u.1)
  let S : Set ((Fin n → ℝ) × M) := {u | F u < s}
  have hEntry (j k : Fin n) : Measurable (fun m : M => C m j k) :=
    (measurable_pi_apply k).comp ((measurable_pi_apply j).comp (measurable_coupledFrozenCovariance p i E η hη))
  have hC (j k : Fin n) : Measurable (fun m : M => chosenCavityCovariance full (C m) j k) := by
    cases full
    · by_cases he : j = k
      · subst k; simpa [chosenCavityCovariance, C] using hEntry j j
      · simp [chosenCavityCovariance,Matrix.diagonal_apply_ne _ he]
    · simpa [chosenCavityCovariance, C] using hEntry j k
  have hF : Measurable F := by
    dsimp only [F, dotProduct, Matrix.mulVec]
    exact Finset.measurable_fun_sum _ fun j _ =>
      ((measurable_pi_apply j).comp measurable_fst).mul
        (Finset.measurable_fun_sum _ fun k _ => ((hC j k).comp measurable_snd).mul
          ((measurable_pi_apply k).comp measurable_fst))
  have hS : MeasurableSet S := measurableSet_lt hF measurable_const
  let split (x : UpperIndex n → ℝ × ℝ) :=
    ((fun j : Fin n => f (x (rowUpperIndex i j))), (fun a : {a : UpperIndex n // ¬ IncidentTo i a} => x a))
  let frow (r : Fin n → ℝ × ℝ) : Fin n → ℝ := fun j => f (r j)
  have hRowMap : MeasurePreserving frow (Measure.pi (fun _ : Fin n => law.joint)) P :=
    ⟨Measurable.of_eval fun j => hf.comp (measurable_pi_apply j), Measure.pi_map_pi fun _ => hf.aemeasurable⟩
  have hSplit : MeasurePreserving split (coupledUpperPairs law n) (P.prod Q) :=
    (hRowMap.prod (MeasurePreserving.id Q)).comp (measurePreserving_coupledUpperPairs_row_minor law i)
  have hMinor : MeasurePreserving (fun x => (split x).2) (coupledUpperPairs law n) Q :=
    measurePreserving_snd.comp hSplit
  have hRemoved : MeasurePreserving (removedFromPairs p (n := n)) (coupledUpperPairs law n) (removedLawAtCutoff p law n) :=
    ⟨measurable_removedFromPairs p n, map_coupledUpperPairs_removed p law n⟩
  have hQ : Q.real Gᶜ ≤ e := by
    rw [← hMinor.map_eq, map_measureReal_apply hMinor.measurable hGood.compl]
    have hEq : (fun x => (split x).2) ⁻¹' Gᶜ =
        removedFromPairs p ⁻¹' {x | ¬good (cavityCovariance x i E η)} := by
      ext x
      change (¬good (coupledFrozenCovariance p i E η (fun a => x a))) ↔
        ¬good (cavityCovariance (removedFromPairs p x) i E η)
      rw [coupledFrozenCovariance_eq_cavityCovariance]
    rw [hEq, ← map_measureReal_apply hRemoved.measurable hBadM, hRemoved.map_eq]
    exact hBad
  have hEq : {x : UpperIndex n → ℝ × ℝ |
      let A := chosenCavityCovariance full (cavityCovariance (removedFromPairs p x) i E η)
      let v := fun j => f (x (rowUpperIndex i j))
      v ⬝ᵥ (A *ᵥ v) < s} = split ⁻¹' S := by
    ext x
    change _ < s ↔ (split x).1 ⬝ᵥ (chosenCavityCovariance full (C (split x).2) *ᵥ (split x).1) < s
    simp only [split, C, coupledFrozenCovariance_eq_cavityCovariance]
  rw [hEq, ← map_measureReal_apply hSplit.measurable hS, hSplit.map_eq]
  exact (measureReal_prod_le_of_good_sections P Q hS hGood hc (fun m hm => hRow m hm)).trans
    (add_le_add_right hQ c)


private theorem cavityCovariance_apply_of_ne {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (j k : {j : Fin n // j ≠ i}) (E η : ℝ) (hη : 0 < η) :
    cavityCovariance x i E η j k = (minorResolvent x i E η j k).im := by
  simp [cavityCovariance, frozenCavityCovariance, j.property,k.property,
    minorResolvent_apply_eq_padded x i j k E η hη.ne']

/-- The diagonal real covariance form is the imaginary part of the manuscript
sum with the same row. -/
theorem dotProduct_diagonal_cavityCovariance_eq {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E η : ℝ) (hη : 0 < η) (v : Fin n → ℝ) :
    v ⬝ᵥ (chosenCavityCovariance false (cavityCovariance x i E η) *ᵥ v) =
      (∑ j : {j : Fin n // j ≠ i}, (v j)^2 • minorResolvent x i E η j j).im := by
  unfold dotProduct
  simp only [chosenCavityCovariance, Bool.false_eq_true, ite_false, Matrix.mulVec_diagonal,
    Matrix.diag_apply, Complex.im_sum, Complex.smul_im, smul_eq_mul]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp only [cavityCovariance, frozenCavityCovariance, Matrix.of_apply, or_self, ite_true,
    zero_mul, mul_zero, zero_add] at ⊢
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := cavityCovariance_apply_of_ne x i j j E η hη
  simp only [cavityCovariance, frozenCavityCovariance, Matrix.of_apply, or_self,
    ite_eq_right j.property] at h ⊢
  rw [h]
  ring

/-- The full real covariance form is the imaginary part of the full quadratic
sum over the active row coordinates. -/
theorem dotProduct_full_cavityCovariance_eq {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E η : ℝ) (hη : 0 < η) (v : Fin n → ℝ) :
    v ⬝ᵥ (chosenCavityCovariance true (cavityCovariance x i E η) *ᵥ v) =
      (∑ j : {j : Fin n // j ≠ i}, ∑ k : {k : Fin n // k ≠ i},
        (v j*v k) • minorResolvent x i E η j k).im := by
  unfold dotProduct Matrix.mulVec
  simp only [chosenCavityCovariance, ite_true, Complex.im_sum, Complex.smul_im, smul_eq_mul]
  let A := cavityCovariance x i E η
  let J := {j : Fin n // j ≠ i}
  let term (j k : Fin n) := A j k * v k
  change (∑ j : Fin n, v j*(∑ k : Fin n, term j k)) =
    ∑ j : J, ∑ k : J, (v j*v k)*(minorResolvent x i E η j k).im
  have hi : (∑ k : Fin n, term i k) = 0 := Finset.sum_eq_zero fun k _ => by
    simp [term,A,cavityCovariance,frozenCavityCovariance]
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun j : Fin n => v j*(∑ k : Fin n, term j k)) i,
    hi, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : term j i = 0 := by simp [term,A,cavityCovariance,frozenCavityCovariance]
  rw [Fintype.sum_eq_add_sum_subtype_ne (term j) i, hj, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [term,A]
  rw [cavityCovariance_apply_of_ne x i j k E η hη]
  ring

/-- `stestimate`: the full imaginary quadratic equals `Im (S_i - T_i)`. -/
theorem dotProduct_retained_full_cavityCovariance_eq {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E η : ℝ) (hη : 0 < η) :
    let v := fun j => symmetricFill x i j
    v ⬝ᵥ (chosenCavityCovariance true (cavityCovariance x i E η) *ᵥ v) =
      (diagonalCavitySum x i E η - singleSiteCavityError x i E η).im := by
  dsimp only
  rw [dotProduct_full_cavityCovariance_eq x i E η hη,
    sum_quadratic_eq_diagonal_add_offDiagonal (minorResolvent x i E η)
      (fun j : {j : Fin n // j ≠ i} => symmetricFill x i j)]
  simp only [diagonalCavitySum, singleSiteCavityError, offDiagonalCavity, id_eq,
    Complex.sub_im, Complex.add_im, Complex.ofReal_im, zero_sub, sub_neg_eq_add]

end LevyProbe
