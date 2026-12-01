module

public import Local.SchurDenominators
public import Local.ConditionalProduct

/-! Exact conditional row/minor coordinates for the bulk denominator induction. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace LevyProbe

/-- `lambda1lambda2`, `lambda3`: keep the row entries with both sites retained
and store the rest of the matrix away from the pivot separately. -/
def activeRowSplit {n : ℕ} {A : Type*} (I : Finset (Fin n)) (i : Fin n)
    (x : UpperIndex n → A) :
    (ActiveSites (insert i I) → A) × ({a : UpperIndex n // ¬ IncidentTo i a} → A) :=
  (fun j => x (rowUpperIndex i j), fun a => x a)

theorem measurePreserving_activeRowSplit {n : ℕ} {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (I : Finset (Fin n)) (i : Fin n) :
    MeasurePreserving (activeRowSplit I i) (Measure.pi fun _ : UpperIndex n => μ)
      ((Measure.pi fun _ : ActiveSites (insert i I) => μ).prod
        (Measure.pi fun _ : {a : UpperIndex n // ¬ IncidentTo i a} => μ)) := by
  let J := ActiveSites (insert i I)
  let M := {a : UpperIndex n // ¬ IncidentTo i a}
  have hSplit := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ)
    (fun j => j ∉ insert i I)
  have hRow : MeasurePreserving (fun row : Fin n → A => fun j : J => row j)
      (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : J => μ) :=
    measurePreserving_fst.comp hSplit
  exact (hRow.prod (MeasurePreserving.id (Measure.pi fun _ : M => μ))).comp
    (measurePreserving_upperPairs_row_minor μ i)

/-- `lambda3`: recover the fixed minor from the original paired coordinates
outside the pivot, then take its actual active imaginary covariance. -/
def conditionalMinorCovariance {α : ℝ} (p : Cutoffs α) {n : ℕ} (I : Finset (Fin n))
    (i : Fin n) (E η : ℝ) (m : {a : UpperIndex n // ¬ IncidentTo i a} → ℝ × ℝ) :
    Matrix (ActiveSites (insert i I)) (ActiveSites (insert i I)) ℝ :=
  activeMinorImaginaryMatrix (paddedCavityMinor i (fun a => removalEntryValue p.toRemovalCutoff n (m a)))
    (insert i I) E η

theorem measurable_conditionalMinorCovariance_apply {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (I : Finset (Fin n)) (i : Fin n) (E η : ℝ) (hη : η ≠ 0)
    (j k : ActiveSites (insert i I)) :
    Measurable (fun m => conditionalMinorCovariance p I i E η m j k) := by
  have hv : Measurable (fun m : {a : UpperIndex n // ¬ IncidentTo i a} → ℝ × ℝ =>
      fun a => removalEntryValue p.toRemovalCutoff n (m a)) :=
    Measurable.of_eval fun a => (measurable_removalEntryValue p.toRemovalCutoff n).comp (measurable_pi_apply a)
  have hc : Measurable (fun x : UpperEntries n => (resolventEntry x j.val k.val E η).im) :=
    Complex.continuous_im.measurable.comp
      (continuous_resolventEntry j.val k.val E η hη).measurable
  exact hc.comp ((measurable_zeroSites (insert i I)).comp ((measurable_paddedCavityMinor i).comp hv))

private theorem zeroSites_after_pivot_zero {n : ℕ} (x : UpperEntries n)
    (J : Finset (Fin n)) {i : Fin n} (hi : i ∈ J) :
    zeroSites (zeroSites x {i}) J = zeroSites x J := by
  funext a
  by_cases ha : a.1.1 ∈ J ∨ a.1.2 ∈ J
  · simp [zeroSites, ha]
  · have hb : ¬ (a.1.1 = i ∨ a.1.2 = i) := by
      rintro (h|h)
      · exact ha (Or.inl (h.symm ▸ hi))
      · exact ha (Or.inr (h.symm ▸ hi))
    simp [zeroSites, ha, hb]

theorem conditionalMinorCovariance_activeRowSplit {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (I : Finset (Fin n)) (i : Fin n) (E η : ℝ) (x : UpperIndex n → ℝ × ℝ) :
    conditionalMinorCovariance p I i E η (activeRowSplit I i x).2 =
      activeMinorImaginaryMatrix (removedFromPairs p.toRemovalCutoff x) (insert i I) E η := by
  have h := paddedCavityMinor_cavitySplit i (removedFromPairs p.toRemovalCutoff x)
  change paddedCavityMinor i (fun a => removalEntryValue p.toRemovalCutoff n (x a)) =
    zeroSites (removedFromPairs p.toRemovalCutoff x) {i} at h
  unfold conditionalMinorCovariance activeMinorImaginaryMatrix activeRowSplit
  dsimp only
  rw [h, zeroSites_after_pivot_zero _ _ (Finset.mem_insert_self ..)]

theorem activeDiagonalQuadratic_im_eq_dotProduct {n : ℕ} (x : UpperEntries n)
    (J : Finset (Fin n)) (E η : ℝ) (v : ActiveSites J → ℝ) :
    (activeDiagonalQuadratic x J E η v).im =
      v ⬝ᵥ (Matrix.diagonal (fun j => activeMinorImaginaryMatrix x J E η j j) *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec_diagonal, activeDiagonalQuadratic, Complex.im_sum,
    Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    activeMinorImaginaryMatrix, Matrix.of_apply, diagonalResolvent]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem activeFullQuadratic_im_eq_dotProduct {n : ℕ} (x : UpperEntries n)
    (J : Finset (Fin n)) (E η : ℝ) (v : ActiveSites J → ℝ) :
    (activeFullQuadratic x J E η v).im = v ⬝ᵥ (activeMinorImaginaryMatrix x J E η *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, activeFullQuadratic, Complex.im_sum,
    Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    activeMinorImaginaryMatrix, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl fun k _ => by ring

theorem activeRemovedCavitySum_im_eq_conditional {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (x : UpperIndex n → ℝ × ℝ) (I : Finset (Fin n)) (i : Fin n) (E η : ℝ) :
    let A := conditionalMinorCovariance p I i E η (activeRowSplit I i x).2
    let v := fun j => removalEntryValue p.toRemovalCutoff n ((activeRowSplit I i x).1 j)
    (activeRemovedCavitySum p.toRemovalCutoff x I i E η).im = v ⬝ᵥ (Matrix.diagonal (fun j => A j j) *ᵥ v) := by
  dsimp only
  rw [conditionalMinorCovariance_activeRowSplit]
  unfold activeRemovedCavitySum
  exact activeDiagonalQuadratic_im_eq_dotProduct _ _ _ _ _

theorem activeStableCavitySum_im_eq_conditional {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (x : UpperIndex n → ℝ × ℝ) (I : Finset (Fin n)) (i : Fin n) (E η : ℝ) :
    let A := conditionalMinorCovariance p I i E η (activeRowSplit I i x).2
    let v := fun j => stableEntryValue α n ((activeRowSplit I i x).1 j)
    (activeStableCavitySum p.toRemovalCutoff x I i E η).im = v ⬝ᵥ (Matrix.diagonal (fun j => A j j) *ᵥ v) := by
  dsimp only
  rw [conditionalMinorCovariance_activeRowSplit]
  unfold activeStableCavitySum
  exact activeDiagonalQuadratic_im_eq_dotProduct _ _ _ _ _

theorem activeRemovedCavitySum_sub_error_im_eq_conditional {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (x : UpperIndex n → ℝ × ℝ) (I : Finset (Fin n)) (i : Fin n) (E η : ℝ) :
    let A := conditionalMinorCovariance p I i E η (activeRowSplit I i x).2
    let v := fun j => removalEntryValue p.toRemovalCutoff n ((activeRowSplit I i x).1 j)
    (activeRemovedCavitySum p.toRemovalCutoff x I i E η - activePivotError (removedFromPairs p.toRemovalCutoff x) I i E η).im =
      v ⬝ᵥ (A *ᵥ v) := by
  dsimp only
  rw [conditionalMinorCovariance_activeRowSplit, ← activeFullQuadratic_im_eq_dotProduct]
  rw [activeFullQuadratic_eq_diagonal_add_offDiagonal]
  simp [activeRemovedCavitySum, activePivotError, Complex.sub_im, Complex.add_im,
    sub_neg_eq_add, activeRowSplit, symmetricFill, removedFromPairs, rowUpperIndex]
  rfl


/-- Coordinatewise measurable maps preserve the finite product structure. -/
theorem measureReal_pi_preimage_eq_map_marginal {J A B : Type*} [Fintype J]
    [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) [IsProbabilityMeasure μ]
    (f : A → B) (hf : Measurable f) {S : Set (J → B)} (hS : MeasurableSet S) :
    (Measure.pi fun _ : J => μ).real ((fun x : J → A => fun j => f (x j)) ⁻¹' S) =
      (Measure.pi fun _ : J => μ.map f).real S := by
  let _ : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hF : Measurable (fun x : J → A => fun j => f (x j)) :=
    Measurable.of_eval fun j => hf.comp (measurable_pi_apply j)
  rw [← map_measureReal_apply hF hS, Measure.pi_map_pi (fun _ => hf.aemeasurable)]

private theorem quadraticForm_submatrix_equiv {J K : Type*} [Fintype J] [Fintype K]
    (e : J ≃ K) (A : Matrix K K ℝ) (v : K → ℝ) :
    (v ∘ e) ⬝ᵥ (A.submatrix e e *ᵥ (v ∘ e)) = v ⬝ᵥ (A *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Function.comp_apply, Matrix.submatrix_apply]
  have hInner (j : J) :
      (∑ k : J, v (e j) * (A (e j) (e k) * v (e k))) =
        ∑ k : K, v (e j) * (A (e j) k * v k) :=
    e.sum_comp (fun k => v (e j)*(A (e j) k*v k))
  simp_rw [hInner]
  exact e.sum_comp (fun j => ∑ k : K, v j*(A j k*v k))

/-- A real quadratic-form tail on a homogeneous product is invariant under
reindexing the coordinates and covariance together. -/
theorem measureReal_pi_quadratic_reindex {J K : Type*} [Fintype J] [Fintype K]
    (e : J ≃ K) (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Matrix K K ℝ) (η s : ℝ) :
    (Measure.pi fun _ : J => μ).real {v | η + v ⬝ᵥ (A.submatrix e e *ᵥ v) < s} =
      (Measure.pi fun _ : K => μ).real {v | η + v ⬝ᵥ (A *ᵥ v) < s} := by
  let F (v : K → ℝ) := v ∘ e
  have hMap : MeasurePreserving F (Measure.pi fun _ : K => μ) (Measure.pi fun _ : J => μ) :=
    (measurePreserving_piCongrLeft (fun _ : K => μ) e).symm
      (MeasurableEquiv.piCongrLeft (fun _ : K => ℝ) e)
  have hS : MeasurableSet {v : J → ℝ | η + v ⬝ᵥ (A.submatrix e e *ᵥ v) < s} := by
    apply measurableSet_lt _ measurable_const
    unfold dotProduct Matrix.mulVec
    fun_prop
  rw [← hMap.map_eq, map_measureReal_apply hMap.measurable hS]
  congr 1
  ext v
  simp only [mem_preimage, mem_ofPred_eq, F, quadraticForm_submatrix_equiv]

end LevyProbe
