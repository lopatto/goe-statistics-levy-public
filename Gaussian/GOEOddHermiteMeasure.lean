module

public import Gaussian.GOEOddHermiteExtension
public import Gaussian.GOEAtomMarginal

/-! Integration over the oscillator line with one added point. The
extended determinant has exactly one nonzero choice of the number of
added coordinates, with one term per possible position. -/

@[expose] public section

noncomputable section

open Equiv Filter Matrix MeasureTheory Set TauCeti
open scoped BigOperators ENNReal Matrix

namespace LevyProbe

/-- Add one distinguished point with unit mass to the given oscillator measure. -/
def goeExtendedMeasure (μ : Measure ℝ) : Measure (WithTop ℝ) :=
  μ.map (fun x : ℝ => (x : WithTop ℝ)) + Measure.dirac ⊤

private instance sigmaFinite_goeExtendedMeasure_map (μ : Measure ℝ) [SigmaFinite μ] :
    SigmaFinite (μ.map (fun x : ℝ => (x : WithTop ℝ))) :=
  WithTop.isOpenEmbedding_coe.measurableEmbedding.sigmaFinite_map

instance sigmaFinite_goeExtendedMeasure (μ : Measure ℝ) [SigmaFinite μ] :
    SigmaFinite (goeExtendedMeasure μ) := by
  unfold goeExtendedMeasure
  infer_instance

private def goeExtendedFactor (μ : Measure ℝ) : Option (Fin 1) → Measure (WithTop ℝ)
  | none => μ.map (fun x : ℝ => (x : WithTop ℝ))
  | some _ => Measure.dirac ⊤

private instance sigmaFinite_goeExtendedFactor (μ : Measure ℝ) [SigmaFinite μ] (j : Option (Fin 1)) :
    SigmaFinite (goeExtendedFactor μ j) := by
  cases j <;> unfold goeExtendedFactor <;> infer_instance

private theorem pi_goeExtendedMeasure_eq_sum (n : ℕ) (μ : Measure ℝ) [SigmaFinite μ] :
    Measure.pi (fun _ : Fin (n + 1) => goeExtendedMeasure μ) =
      ∑ σ : Fin (n + 1) → Option (Fin 1), Measure.pi (fun i => goeExtendedFactor μ (σ i)) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [← Measure.sum_fintype, Measure.sum_apply _ (MeasurableSet.univ_pi hs), tsum_fintype]
  simp only [Measure.pi_pi]
  have hFactor (i : Fin (n + 1)) :
      goeExtendedMeasure μ (s i) = ∑ j : Option (Fin 1), goeExtendedFactor μ j (s i) := by
    rw [goeExtendedMeasure, add_apply, Fintype.sum_option]
    simp [goeExtendedFactor]
  simp_rw [hFactor]
  simpa only [Fintype.piFinset_univ] using
    (Finset.sum_prod_piFinset (Finset.univ : Finset (Option (Fin 1)))
      (fun i j => goeExtendedFactor μ j (s i)))

/-- Every extended basis function is integrable under the added-point
measure as soon as the original Hermite modes are integrable. -/
theorem integrable_goeExtendedHermite (n : ℕ) (μ : Measure ℝ)
    (hInt : ∀ i : Fin n, Integrable (hermiteFunction i) μ) (i : Fin (n + 1)) :
    Integrable (goeExtendedHermite n i) (goeExtendedMeasure μ) := by
  unfold goeExtendedMeasure
  apply Integrable.add_measure _ (integrable_dirac eNorm_lt_top)
  rw [integrable_map_measure (measurable_goeExtendedHermite n i).aestronglyMeasurable
    WithTop.measurable_coe.aemeasurable]
  induction i using Fin.lastCases with
  | last =>
    have hZero : goeExtendedHermite n (Fin.last n) ∘ (fun x : ℝ => (x : WithTop ℝ)) = 0 := by
      funext x
      simp
    simp [hZero]
  | cast i =>
    have hEq : goeExtendedHermite n i.castSucc ∘ (fun x : ℝ => (x : WithTop ℝ)) = hermiteFunction i := by
      funext x
      simp
    rw [hEq]
    exact hInt i

private theorem integrable_goeExtendedHermite_goeExtendedFactor (n : ℕ) (μ : Measure ℝ)
    (hInt : ∀ i : Fin n, Integrable (hermiteFunction i) μ) (i : Fin (n + 1)) (j : Option (Fin 1)) :
    Integrable (goeExtendedHermite n i) (goeExtendedFactor μ j) := by
  apply (integrable_goeExtendedHermite n μ hInt i).mono_measure
  cases j with
  | none => exact Measure.le_add_right (le_refl _)
  | some j => exact Measure.le_add_left (le_refl _)

/-- The absolute determinant of the extended Hermite functions. -/
def goeExtendedHermiteWeight (n : ℕ) (x : Fin (n + 1) → WithTop ℝ) : ℝ :=
  |(evaluationMatrix (goeExtendedHermite n) x).det|

theorem measurable_goeExtendedHermiteWeight (n : ℕ) : Measurable (goeExtendedHermiteWeight n) := by
  have h : Measurable (evaluationMatrix (goeExtendedHermite n)) :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
      (measurable_goeExtendedHermite n i).comp (measurable_pi_apply j)
  have hDet : Continuous (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => A.det) :=
    continuous_id.matrix_det
  change Measurable (fun x => |(evaluationMatrix (goeExtendedHermite n) x).det|)
  simpa only [Function.comp_apply, Real.norm_eq_abs] using (hDet.measurable.comp h).norm

private theorem goeExtendedHermiteWeight_comp_perm {n : ℕ} (x : Fin (n + 1) → WithTop ℝ)
    (σ : Perm (Fin (n + 1))) : goeExtendedHermiteWeight n (x ∘ σ) = goeExtendedHermiteWeight n x := by
  unfold goeExtendedHermiteWeight
  have h : evaluationMatrix (goeExtendedHermite n) (x ∘ σ) =
      (evaluationMatrix (goeExtendedHermite n) x).submatrix id σ := rfl
  rw [h]
  exact Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) σ _

private theorem ae_goeExtendedFactor_eq_top_iff (μ : Measure ℝ) (j : Option (Fin 1)) :
    ∀ᵐ x ∂goeExtendedFactor μ j, x = ⊤ ↔ j = some 0 := by
  cases j with
  | none =>
    change ∀ᵐ x ∂μ.map (fun x : ℝ => (x : WithTop ℝ)), x = ⊤ ↔ (none : Option (Fin 1)) = some 0
    rw [WithTop.isOpenEmbedding_coe.measurableEmbedding.ae_map_iff]
    simp
  | some j =>
    have : j = 0 := Subsingleton.elim _ _
    subst j
    simp [goeExtendedFactor]

private theorem integral_goeExtendedHermiteWeight_eq_zero_of_not_full (n : ℕ)
    (μ : Measure ℝ) [SigmaFinite μ] (σ : Fin (n + 1) → Option (Fin 1))
    (hn : ¬IsFullGOEAtomAssignment σ) :
    (∫ x, goeExtendedHermiteWeight n x ∂Measure.pi (fun i => goeExtendedFactor μ (σ i))) = 0 := by
  have hAE : ∀ᵐ x ∂Measure.pi (fun i => goeExtendedFactor μ (σ i)),
      ∀ i, x i = ⊤ ↔ σ i = some 0 :=
    ae_all_iff.2 fun i => (Measure.tendsto_eval_ae_ae (μ := fun j : Fin (n + 1) =>
      goeExtendedFactor μ (σ j)) (i := i)).eventually
      (ae_goeExtendedFactor_eq_top_iff μ (σ i))
  apply integral_eq_zero_of_ae
  filter_upwards [hAE] with x hx
  change goeExtendedHermiteWeight n x = 0
  have hOne : ¬∃! i, x i = ⊤ := by
    intro h
    apply hn
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simpa only [hx] using h
  by_cases hSome : ∃ i, x i = ⊤
  · obtain ⟨i, hi⟩ := hSome
    have hOther : ∃ j, x j = ⊤ ∧ j ≠ i := by
      by_contra! hh
      exact hOne ⟨i, hi, hh⟩
    obtain ⟨j, hj, hji⟩ := hOther
    unfold goeExtendedHermiteWeight
    rw [det_evaluationMatrix_eq_zero_of_not_injective _ _
      (fun hInj => hji (hInj (hj.trans hi.symm))), abs_zero]
  · unfold goeExtendedHermiteWeight
    rw [det_goeExtendedHermite_eq_zero_of_finite n x (not_exists.mp hSome), abs_zero]

private theorem integral_goeExtendedHermiteWeight_assignment (n : ℕ)
    (μ : Measure ℝ) [SigmaFinite μ] (ρ : Fin 1 ↪ Fin (n + 1)) :
    (∫ x, goeExtendedHermiteWeight n x ∂Measure.pi
      (fun i => goeExtendedFactor μ (goeAtomAssignment ρ i))) = 2 * goeAbsHermitePartition n μ := by
  classical
  let a := ρ 0
  let ν (i : Fin (n + 1)) := goeExtendedFactor μ (goeAtomAssignment ρ i)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => WithTop ℝ) a
  have ha : ν a = Measure.dirac ⊤ := by
    change goeExtendedFactor μ (goeAtomAssignment ρ (ρ 0)) = Measure.dirac ⊤
    rw [(goeAtomAssignment_eq_some_iff ρ (ρ 0) 0).2 rfl, goeExtendedFactor]
  have hs : (fun j : Fin n => ν (a.succAbove j)) = fun _ => μ.map (fun x : ℝ => (x : WithTop ℝ)) := by
    funext j
    have hj : goeAtomAssignment ρ (a.succAbove j) = none := by
      cases he : goeAtomAssignment ρ (a.succAbove j) with
      | none => rfl
      | some l =>
        have hl : l = 0 := Subsingleton.elim _ _
        subst l
        have hEq := (goeAtomAssignment_eq_some_iff _ _ _).1 he
        exact False.elim (Fin.succAbove_ne a j hEq.symm)
    change goeExtendedFactor μ (goeAtomAssignment ρ (a.succAbove j)) = _
    rw [hj, goeExtendedFactor]
  have hE : MeasurePreserving e (Measure.pi ν)
      ((ν a).prod (Measure.pi fun j => ν (a.succAbove j))) := measurePreserving_piFinSuccAbove ν a
  change (∫ x, goeExtendedHermiteWeight n x ∂Measure.pi ν) = _
  rw [← hE.symm.integral_comp' (goeExtendedHermiteWeight n), ha, hs, Measure.dirac_prod,
    (measurableEmbedding_prodMk_left (⊤ : WithTop ℝ)).integral_map]
  rw [← Measure.pi_map_pi (μ := fun _ : Fin n => μ)
    (f := fun _ (x : ℝ) => (x : WithTop ℝ)) (fun _ => WithTop.measurable_coe.aemeasurable)]
  have hMap : Measurable (fun x : Fin n → ℝ => fun j => (x j : WithTop ℝ)) :=
    Measurable.of_eval fun j => (measurable_pi_apply j).withTop_coe
  have hW : Measurable (fun z : Fin n → WithTop ℝ => goeExtendedHermiteWeight n (e.symm (⊤, z))) :=
    ((measurable_goeExtendedHermiteWeight n).comp e.symm.measurable).comp measurable_prodMk_left
  rw [integral_map hMap.aemeasurable hW.aestronglyMeasurable, goeAbsHermitePartition, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  let τ : Perm (Fin (n + 1)) := (finSuccEquiv' a).trans finSuccEquivLast.symm
  let y : Fin n → WithTop ℝ := fun j => x j
  let z : Fin (n + 1) → WithTop ℝ := Fin.snoc y ⊤
  have hForm : e.symm (⊤, y) = z ∘ τ := by
    funext j
    change @Fin.insertNth n (fun _ => WithTop ℝ) a ⊤ y j = z (τ j)
    refine Fin.succAboveCases a ?_ (fun l => ?_) j
    · simp [τ, z]
    · simp [τ, z]
  change goeExtendedHermiteWeight n (e.symm (⊤, y)) = 2 * |(hermiteEvaluationMatrix n x).det|
  rw [hForm, goeExtendedHermiteWeight_comp_perm, goeExtendedHermiteWeight]
  dsimp only [z, y]
  rw [det_goeExtendedHermite_snoc_top n x, abs_mul]
  norm_num

/-- `universalityperturbation2`: the partition integral on the augmented
oscillator line is twice the odd Hermite partition per position of the added point. -/
theorem integral_goeExtendedHermiteWeight (n : ℕ) (μ : Measure ℝ) [SigmaFinite μ]
    (hInt : ∀ i : Fin n, Integrable (hermiteFunction i) μ) :
    (∫ x, goeExtendedHermiteWeight n x ∂Measure.pi (fun _ => goeExtendedMeasure μ)) =
      ((n + 1 : ℕ) : ℝ) * (2 * goeAbsHermitePartition n μ) := by
  classical
  let I (σ : Fin (n + 1) → Option (Fin 1)) :=
    ∫ x, goeExtendedHermiteWeight n x ∂Measure.pi (fun i => goeExtendedFactor μ (σ i))
  have hσ (σ : Fin (n + 1) → Option (Fin 1)) :
      Integrable (goeExtendedHermiteWeight n) (Measure.pi fun i => goeExtendedFactor μ (σ i)) :=
    (integrable_det_evaluationMatrix_pi (goeExtendedHermite n)
      (fun i j => integrable_goeExtendedHermite_goeExtendedFactor n μ hInt i (σ j))).abs
  rw [pi_goeExtendedMeasure_eq_sum, integral_finsetSum_measure (fun σ _ => hσ σ)]
  change (∑ σ, I σ) = _
  calc
    _ = ∑ σ, if IsFullGOEAtomAssignment σ then I σ else 0 := by
      apply Finset.sum_congr rfl
      intro σ _
      by_cases h : IsFullGOEAtomAssignment σ
      · simp [h]
      · simp [h, I, integral_goeExtendedHermiteWeight_eq_zero_of_not_full n μ σ h]
    _ = ∑ σ : {σ : Fin (n + 1) → Option (Fin 1) // IsFullGOEAtomAssignment σ}, I σ.1 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _
    _ = ∑ ρ : Fin 1 ↪ Fin (n + 1), I (goeAtomAssignment ρ) :=
      ((goeAtomFullAssignmentEquiv (n + 1) 1).sum_comp
        (fun σ : {σ : Fin (n + 1) → Option (Fin 1) // IsFullGOEAtomAssignment σ} => I σ.1)).symm
    _ = _ := by
      simp_rw [I, integral_goeExtendedHermiteWeight_assignment]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr Equiv.embeddingUnique, Fintype.card_fin, nsmul_eq_mul]

end LevyProbe
