module

public import Local.MinorConditional
public import Local.InversePowerExpectation
public import Limiting.StableRowInverseMoment

/-! The actual coupled removal matrix has the exact stable-row inverse moments. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Real

namespace LevyProbe

/-- Rotate the actual retained diagonal resolvent, reconstructed from the coordinates
outside the pivot, into the open right half-plane. -/
def conditionalMinorRotatedDiagonal {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (I : Finset (Fin n)) (i : Fin n) (E η : ℝ)
    (m : {a : UpperIndex n // ¬ IncidentTo i a} → ℝ × ℝ)
    (j : ActiveSites (insert i I)) : ℂ :=
  -Complex.I * diagonalResolvent
    (zeroSites (paddedCavityMinor i (fun a => removalEntryValue p.toRemovalCutoff n (m a))) (insert i I)) j.val E η

theorem measurable_conditionalMinorRotatedDiagonal {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (I : Finset (Fin n)) (i : Fin n) (E η : ℝ) (hη : η ≠ 0)
    (j : ActiveSites (insert i I)) :
    Measurable (fun m => conditionalMinorRotatedDiagonal p I i E η m j) := by
  unfold conditionalMinorRotatedDiagonal diagonalResolvent
  have hEntry : Measurable (fun m : {a : UpperIndex n // ¬ IncidentTo i a} → ℝ × ℝ =>
    fun a => removalEntryValue p.toRemovalCutoff n (m a)) :=
    Measurable.of_eval fun a => (measurable_removalEntryValue p.toRemovalCutoff n).comp (measurable_pi_apply a)
  have hc : Measurable (fun x : UpperEntries n => resolventEntry x j.val j.val E η) :=
    (continuous_resolventEntry j.val j.val E η hη).measurable
  have hm := ((measurable_zeroSites (insert i I)).comp ((measurable_paddedCavityMinor i).comp hEntry))
  exact measurable_const.mul (hc.comp hm)

theorem re_conditionalMinorRotatedDiagonal_pos {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (I : Finset (Fin n)) (i : Fin n) (E η : ℝ) (hη : 0 < η)
    (m : {a : UpperIndex n // ¬ IncidentTo i a} → ℝ × ℝ) (j : ActiveSites (insert i I)) :
    0 < (conditionalMinorRotatedDiagonal p I i E η m j).re := by
  unfold conditionalMinorRotatedDiagonal
  rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
  exact diagonalResolvent_im_pos _ _ E η hη

theorem conditionalMinorRotatedDiagonal_activeRowSplit {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (I : Finset (Fin n)) (i : Fin n) (E η : ℝ)
    (x : UpperIndex n → ℝ × ℝ) (j : ActiveSites (insert i I)) :
    conditionalMinorRotatedDiagonal p I i E η (activeRowSplit I i x).2 j =
      -Complex.I * diagonalResolvent (zeroSites (removedFromPairs p.toRemovalCutoff x) (insert i I)) j E η := by
  have h := paddedCavityMinor_cavitySplit i (removedFromPairs p.toRemovalCutoff x)
  change paddedCavityMinor i (fun a => removalEntryValue p.toRemovalCutoff n (x a)) =
    zeroSites (removedFromPairs p.toRemovalCutoff x) {i} at h
  have hZero : zeroSites (zeroSites (removedFromPairs p.toRemovalCutoff x) {i}) (insert i I) =
      zeroSites (removedFromPairs p.toRemovalCutoff x) (insert i I) := by
    funext a
    by_cases ha : a.val.1 ∈ insert i I ∨ a.val.2 ∈ insert i I
    · simp only [zeroSites, ite_eq_left ha]
    · have hb : ¬ (a.val.1 = i ∨ a.val.2 = i) := by
        rintro (he | he)
        · apply ha
          exact Or.inl (he.symm ▸ Finset.mem_insert_self i I)
        · apply ha
          exact Or.inr (he.symm ▸ Finset.mem_insert_self i I)
      simp only [zeroSites, ite_eq_right ha, Finset.mem_singleton, ite_eq_right hb]
  unfold conditionalMinorRotatedDiagonal activeRowSplit
  dsimp only
  rw [h,hZero]

private theorem map_stableEntryValue_eq_scaled_stable {α : ℝ} (law : EntryLaw α) (n : ℕ) :
    law.joint.map (stableEntryValue α n) =
      scaledStableMarginal α n (law.joint.map Prod.fst) := by
  unfold stableEntryValue scaledStableMarginal
  rw [Measure.map_map (by fun_prop) measurable_fst]
  rfl

/-- The actual pure stable row and all paired coordinates of its complement form
independent finite products, with the scalar entries scaled at the original size. -/
theorem measurePreserving_activeStableRowSplit {α : ℝ} (law : EntryLaw α) {n : ℕ}
    (I : Finset (Fin n)) (i : Fin n) :
    MeasurePreserving (fun x =>
      ((fun j => stableEntryValue α n ((activeRowSplit I i x).1 j)), (activeRowSplit I i x).2))
      (coupledUpperPairs law n)
      ((Measure.pi fun _ : ActiveSites (insert i I) => scaledStableMarginal α n (law.joint.map Prod.fst)).prod
        (Measure.pi fun _ : {a : UpperIndex n // ¬ IncidentTo i a} => law.joint)) := by
  let _ : IsProbabilityMeasure law.joint := law.probability
  let J := ActiveSites (insert i I)
  let Q := Measure.pi fun _ : {a : UpperIndex n // ¬ IncidentTo i a} => law.joint
  let P := Measure.pi fun _ : J => law.joint
  let U := Measure.pi fun _ : J => law.joint.map (stableEntryValue α n)
  let f (r : J → ℝ × ℝ) (j : J) := stableEntryValue α n (r j)
  have hf : Measurable (stableEntryValue α n) := measurable_stableEntryValue α n
  let _ : IsProbabilityMeasure (law.joint.map (stableEntryValue α n)) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hfP : MeasurePreserving f P U :=
    ⟨Measurable.of_eval fun j => hf.comp (measurable_pi_apply j), Measure.pi_map_pi fun _ => hf.aemeasurable⟩
  have h := (hfP.prod (MeasurePreserving.id Q)).comp (measurePreserving_activeRowSplit law.joint I i)
  have he : Prod.map f id ∘ activeRowSplit I i =
      fun x => ((fun j => stableEntryValue α n ((activeRowSplit I i x).1 j)), (activeRowSplit I i x).2) :=
    rfl
  rw [he] at h
  unfold coupledUpperPairs
  simpa only [U, Q, map_stableEntryValue_eq_scaled_stable] using h

private theorem stableRowDenominator_activeStableRowSplit {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (I : Finset (Fin n)) (i : Fin n) (E η : ℝ) (x : UpperIndex n → ℝ × ℝ) :
    let m := (activeRowSplit I i x).2
    let r := fun j => stableEntryValue α n ((activeRowSplit I i x).1 j)
    stableRowDenominator ((E : ℂ)+(η : ℂ)*Complex.I)
      (conditionalMinorRotatedDiagonal p I i E η m) r =
      cavityDenominator E η (activeStableCavitySum p.toRemovalCutoff x I i E η) := by
  dsimp only
  simp_rw [stableRowDenominator, conditionalMinorRotatedDiagonal_activeRowSplit, cavityDenominator,
    activeStableCavitySum, activeDiagonalQuadratic, mul_add, Finset.mul_sum, activeRowSplit,
    Complex.real_smul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `xigamma`: integrate out the stable row of the actual minor and then average
the scalar Laplace integral over the Gaussian row and the independent minor. -/
theorem integral_cavityStableDenominator_cpow_eq_gaussian_laplace {α : ℝ}
    (hα : α ∈ Ioo 0 2) (p : Cutoffs α) (law : EntryLaw α) {n : ℕ} (hn : 0 < n)
    (I : Finset (Fin n)) (i : Fin n) (E η : ℝ) (hη : 0 < η) {q : ℝ} (hq : 0 < q) :
    let z := (E : ℂ)+(η : ℂ)*Complex.I
    let Q := Measure.pi fun _ : {a : UpperIndex n // ¬ IncidentTo i a} => law.joint
    let G := Measure.pi fun _ : ActiveSites (insert i I) => gaussianReal 0 1
    let A := conditionalMinorRotatedDiagonal p I i E η
    (∫ x, cavityDenominator E η (activeStableCavitySum p.toRemovalCutoff x I i E η) ^ ((-q : ℝ) : ℂ)
      ∂coupledUpperPairs law n) =
      (Real.Gamma q : ℂ)⁻¹ * ∫ m, ∫ g, laplaceMoment (α/2) (q-1) z
        (stableRowLaplaceInput α (stableScale α) n (A m) g) ∂G ∂Q := by
  intro z Q G A
  let J := ActiveSites (insert i I)
  let M := {a : UpperIndex n // ¬ IncidentTo i a} → ℝ × ℝ
  let μ := law.joint.map Prod.fst
  let P := Measure.pi fun _ : J => scaledStableMarginal α n μ
  let _ : IsProbabilityMeasure law.joint := law.probability
  let _ : IsProbabilityMeasure μ := law.stable.1
  let _ : IsProbabilityMeasure (scaledStableMarginal α n μ) := isProbabilityMeasure_scaledStableMarginal α n μ
  let D (w : (J → ℝ) × M) := stableRowDenominator z (A w.2) w.1
  have hz : z.im = η := by simp [z, Complex.mul_im]
  have hA (m : M) (j : J) : 0 ≤ (A m j).re :=
    (re_conditionalMinorRotatedDiagonal_pos p I i E η hη m j).le
  have hD : Measurable D := by
    unfold D stableRowDenominator
    refine measurable_const.add (Finset.measurable_fun_sum _ fun j _ => ?_)
    exact (((measurable_conditionalMinorRotatedDiagonal p I i E η hη.ne' j).comp measurable_snd).mul
      (Complex.continuous_ofReal.measurable.comp (((measurable_pi_apply j).comp measurable_fst).pow_const 2)))
  have hDef (w : (J → ℝ) × M) : η ≤ (D w).re :=
    hz ▸ im_le_stableRowDenominator_re z (hA w.2) w.1
  let F (w : (J → ℝ) × M) := D w ^ ((-q : ℝ) : ℂ)
  have hFi : Integrable F (P.prod Q) := by
    simpa only [F, Complex.ofReal_neg] using
      (integrable_cpow_neg_of_re_ge (P.prod Q) hD hq.le hη hDef)
  let split (x : UpperIndex n → ℝ × ℝ) :=
    ((fun j => stableEntryValue α n ((activeRowSplit I i x).1 j)), (activeRowSplit I i x).2)
  have hSplit : MeasurePreserving split (coupledUpperPairs law n) (P.prod Q) :=
    measurePreserving_activeStableRowSplit law I i
  have hX (x : UpperIndex n → ℝ × ℝ) :
      cavityDenominator E η (activeStableCavitySum p.toRemovalCutoff x I i E η) ^ ((-q : ℝ) : ℂ) = F (split x) :=
    congrArg (fun w : ℂ => w^((-q : ℝ) : ℂ)) (stableRowDenominator_activeStableRowSplit p I i E η x).symm
  have hFm : AEStronglyMeasurable F ((coupledUpperPairs law n).map split) := by
    rw [hSplit.map_eq]
    exact hFi.aestronglyMeasurable
  simp_rw [hX]
  rw [← integral_map hSplit.measurable.aemeasurable hFm, hSplit.map_eq, integral_prod_symm _ hFi]
  have hzPos : 0 < z.im := by rwa [hz]
  change (∫ m, ∫ r, stableRowDenominator z (A m) r ^ ((-q : ℝ) : ℂ) ∂P ∂Q) = _
  calc
    _ = ∫ m, (Real.Gamma q : ℂ)⁻¹ * (∫ g, laplaceMoment (α/2) (q-1) z
      (stableRowLaplaceInput α (stableScale α) n (A m) g) ∂G) ∂Q := by
        refine integral_congr_ae (ae_of_all _ fun m => ?_)
        exact integral_inversePower_scaledStableRow hα.1 hα.2 (stableScale_pos hα)
          law.stable hn hzPos (A m) (hA m) hq
    _ = _ := integral_const_mul ..


/-- `xigamma`: the two stable-denominator expectations are the Gaussian
averages of the manuscript's scalar maps on the actual conditioned minor. -/
theorem integral_cavityStableDenominator_eq_phi_psi {α : ℝ}
    (hα : α ∈ Ioo 0 2) (p : Cutoffs α) (law : EntryLaw α) {n : ℕ} (hn : 0 < n)
    (I : Finset (Fin n)) (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    let z := (E : ℂ)+(η : ℂ)*Complex.I
    let Q := Measure.pi fun _ : {a : UpperIndex n // ¬ IncidentTo i a} => law.joint
    let G := Measure.pi fun _ : ActiveSites (insert i I) => gaussianReal 0 1
    let W := fun m g => stableRowLaplaceInput α (stableScale α) n
      (conditionalMinorRotatedDiagonal p I i E η m) g
    (∫ x, cavityDenominator E η (activeStableCavitySum p.toRemovalCutoff x I i E η) ^ (-(α/2 : ℝ) : ℂ)
      ∂coupledUpperPairs law n) = (∫ m, ∫ g, phi α z (W m g) ∂G ∂Q) ∧
    (∫ x, cavityDenominator E η (activeStableCavitySum p.toRemovalCutoff x I i E η) ^ (-(1 : ℝ) : ℂ)
      ∂coupledUpperPairs law n) = ∫ m, ∫ g, psi α z (W m g) ∂G ∂Q := by
  intro z Q G W
  constructor
  · have h := integral_cavityStableDenominator_cpow_eq_gaussian_laplace hα p law hn I i E η hη
      (q := α/2) (by linarith [hα.1])
    rw [← Complex.ofReal_neg]
    refine h.trans ?_
    simp_rw [phi_eq_laplaceMoment, div_eq_inv_mul, integral_const_mul, W,z,G,Q]
  · have h := integral_cavityStableDenominator_cpow_eq_gaussian_laplace hα p law hn I i E η hη
      (q := 1) zero_lt_one
    rw [← Complex.ofReal_neg]
    refine h.trans ?_
    simp only [Real.Gamma_one, Complex.ofReal_one, inv_one, one_mul, sub_self,
      psi_eq_laplaceMoment, W,z,G,Q]

/-- `xigamma`: the Laplace input is exactly the average of the diagonal powers
weighted by Gaussian absolute powers divided by their mean. -/
theorem stableRowLaplaceInput_eq_gaussian_average {J : Type*} [Fintype J]
    {α : ℝ} (hα : α ∈ Ioo 0 2) {n : ℕ} (hn : 0 < n) (A : J → ℂ) (g : J → ℝ) :
    stableRowLaplaceInput α (stableScale α) n A g =
      (((n : ℝ) * (∫ x : ℝ, |x|^α ∂gaussianReal 0 1) : ℝ) : ℂ)⁻¹ *
        ∑ j, A j ^ ((α/2 : ℝ) : ℂ) * ((|g j|^α : ℝ) : ℂ) := by
  let a := (2 : ℝ)^(α/2)*(stableScale α)^α
  let b := Real.Gamma (1-α/2)
  let c := ∫ x : ℝ, |x|^α ∂gaussianReal 0 1
  have hb : 0 < b := Real.Gamma_pos_of_pos (by linarith [hα.2])
  have hc : 0 < c := by
    unfold c
    rw [integral_abs_rpow_standardGaussian_eq hα.1]
    exact div_pos (Real.Gamma_pos_of_pos hα.1)
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by linarith [hα.1])))
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hNorm : a*c = b := stableScale_gaussian_abs_rpow_normalization hα.1 hα.2
  have hScale : (a/(n : ℝ))/b = ((n : ℝ)*c)⁻¹ := by
    apply (div_eq_iff hb.ne').mpr
    rw [← hNorm]
    field_simp
  unfold stableRowLaplaceInput stableRowGaussianArgument
  change (((a/(n : ℝ) : ℝ) : ℂ) * _) / (b : ℂ) =
    (((n : ℝ)*c : ℝ) : ℂ)⁻¹ * _
  rw [mul_div_right_comm, ← Complex.ofReal_div, hScale, Complex.ofReal_inv]

end LevyProbe
