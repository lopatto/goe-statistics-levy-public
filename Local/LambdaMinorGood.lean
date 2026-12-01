module

public import Local.LambdaOneStep
public import Local.TraceConcentration
public import EntryLaw.DenominatorScales

/-! Trace and diagonal caps for the complement conditioned on in the denominator iteration. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators Matrix

namespace LevyProbe

/-- The minor event conditions only on the previous active covariance, leaving the tested row independent. -/
def lambdaConditionalMinorGood {α : ℝ} (p : Cutoffs α) {n : ℕ} (I : Finset (Fin n))
    (i : Fin n) (E η ε K ℓ : ℝ) : Set ({a : UpperIndex n // ¬ IncidentTo i a} → ℝ × ℝ) :=
  {m | let A := conditionalMinorCovariance p I i E η m
       ε*(n : ℝ) ≤ A.trace ∧ A.trace ≤ K*(n : ℝ) ∧ ∀ j, A j j ≤ ℓ⁻¹}

theorem measurableSet_lambdaConditionalMinorGood {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (I : Finset (Fin n)) (i : Fin n) (E η ε K ℓ : ℝ) (hη : η ≠ 0) :
    MeasurableSet (lambdaConditionalMinorGood p I i E η ε K ℓ) := by
  have hA := measurable_conditionalMinorCovariance_apply p I i E η hη
  have hTrace : Measurable (fun m => (conditionalMinorCovariance p I i E η m).trace) := by
    unfold Matrix.trace
    exact Finset.measurable_fun_sum _ (fun j _ => hA j j)
  have hCap : MeasurableSet {m | ∀ j, conditionalMinorCovariance p I i E η m j j ≤ ℓ⁻¹} := by
    rw [show {m | ∀ j, conditionalMinorCovariance p I i E η m j j ≤ ℓ⁻¹} =
        ⋂ j : ActiveSites (insert i I), {m | conditionalMinorCovariance p I i E η m j j ≤ ℓ⁻¹}
      from by ext m; simp]
    exact MeasurableSet.iInter fun j => measurableSet_le (hA j j) measurable_const
  exact (measurableSet_le measurable_const hTrace).inter
    ((measurableSet_le hTrace measurable_const).inter hCap)

private theorem norm_activePivotResolvent_le_of_cavity_good {α : ℝ} (p : Cutoffs α)
    {n : ℕ} (x : UpperIndex n → ℝ × ℝ) (J : Finset (Fin n)) (j : ActiveSites J)
    (E η ℓ : ℝ) (hη : 0 < η) (hℓ : 0 < ℓ)
    (h : x ∈ cavityDenominatorsGood p.toRemovalCutoff J j E η ℓ) :
    ‖diagonalResolvent (zeroSites (removedFromPairs p.toRemovalCutoff x) J) j E η‖ ≤ ℓ⁻¹ := by
  let T := activePivotError (removedFromPairs p.toRemovalCutoff x) J j E η
  let S := activeRemovedCavitySum p.toRemovalCutoff x J j E η
  let z := (E : ℂ) + (η : ℂ)*Complex.I
  have hLower : ℓ ≤ (cavityDenominator E η (S-T)).re := h.2.2
  have hEq : cavityDenominator E η (S-T) = Complex.I*(T-z-S) := by
    unfold cavityDenominator z
    ring
  have hNorm : ℓ ≤ ‖T-z-S‖ := by
    have hB := hLower.trans (Complex.re_le_norm _)
    rwa [hEq, norm_mul, Complex.norm_I, one_mul] at hB
  have hR := activePivotResolvent_eq_cavity_reciprocal (removedFromPairs p.toRemovalCutoff x)
    J j.property E η hη.ne'
  change diagonalResolvent (zeroSites (removedFromPairs p.toRemovalCutoff x) J) j E η = (T-z-S)⁻¹ at hR
  rw [hR, norm_inv]
  exact inv_anti₀ hℓ hNorm

private theorem activeTraceResolvent_im_eq_div {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n))
    (E η : ℝ) : (activeTraceResolvent x S E η).im = (activeTraceSum x S E η).im/(n : ℝ) := by
  have hn : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
  unfold activeTraceResolvent
  rw [div_eq_mul_inv, hn, ← Complex.ofReal_inv, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv]

private theorem measurable_im_traceResolvent {n : ℕ} (E η : ℝ) (hη : η ≠ 0) :
    Measurable (fun x : UpperEntries n => (traceResolvent x E η).im) := by
  apply Complex.continuous_im.measurable.comp
  unfold traceResolvent
  exact (Finset.measurable_fun_sum _ fun j _ => (continuous_resolventEntry j j E η hη).measurable).div_const _

/-- The bad conditional minor event is bounded by the previous denominator event
and the trace's imaginary-part concentration. -/
theorem measureReal_lambdaConditionalMinorGood_compl_le {α : ℝ}
    (p : Cutoffs α) (law : EntryLaw α) {n : ℕ} (hn : 0 < n)
    (I : Finset (Fin n)) (i : Fin n) (E η ε ℓ : ℝ)
    (hη : 0 < η) (hε : 0 < ε) (hℓ : 0 < ℓ)
    (hTraceLo : ε ≤ ∫ x, (traceResolvent x E η).im ∂removedLaw p law n)
    (hTraceHi : (∫ x, (traceResolvent x E η).im ∂removedLaw p law n) ≤ ε⁻¹)
    (hErr : 2*((insert i I).card : ℝ)/((n : ℝ)*η) + 4*Real.log n/(Real.sqrt n*η) ≤ ε/2) :
    (Measure.pi fun _ : {a : UpperIndex n // ¬ IncidentTo i a} => law.joint).real
      (lambdaConditionalMinorGood p I i E η (ε/2) (2/ε) ℓ)ᶜ ≤
        (coupledUpperPairs law n).real
          (cavityDenominatorLevelGood p.toRemovalCutoff (n := n) (insert i I).card E η ℓ)ᶜ +
        2*Real.exp (-(Real.log n)^2) := by
  let _ : IsProbabilityMeasure law.joint := law.probability
  let G := lambdaConditionalMinorGood p I i E η (ε/2) (2/ε) ℓ
  let P := coupledUpperPairs law n
  let Q := removedLaw p law n
  let M := Measure.pi fun _ : {a : UpperIndex n // ¬ IncidentTo i a} => law.joint
  let J := insert i I
  let B := cavityDenominatorLevelGood p.toRemovalCutoff (n := n) J.card E η ℓ
  let t := 4*Real.log n/(Real.sqrt n*η)
  let m := ∫ x, (traceResolvent x E η).im ∂Q
  let U : Set (UpperEntries n) := {x | t < |(traceResolvent x E η).im-m|}
  let f : (UpperIndex n → ℝ × ℝ) → ({a : UpperIndex n // ¬ IncidentTo i a} → ℝ × ℝ) :=
    fun x => (activeRowSplit I i x).2
  have hF : MeasurePreserving f P M :=
    measurePreserving_snd.comp (measurePreserving_activeRowSplit law.joint I i)
  have hR : MeasurePreserving (removedFromPairs p.toRemovalCutoff (n := n)) P Q :=
    ⟨measurable_removedFromPairs p.toRemovalCutoff n, map_coupledUpperPairs_removed p.toRemovalCutoff law n⟩
  have hmG : MeasurableSet G := measurableSet_lambdaConditionalMinorGood p I i E η (ε/2) (2/ε) ℓ hη.ne'
  have hmU : MeasurableSet U := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((measurable_im_traceResolvent E η hη.ne').sub_const m))
  have hU : Q.real U ≤ 2*Real.exp (-(Real.log n)^2) := by
    let μ := (scaledEntryLaw law n).map (middlePart ((n : ℝ)^(-p.ν)))
    have hg : Measurable (middlePart ((n : ℝ)^(-p.ν))) := by
      unfold middlePart
      exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const
    let _ : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
    change (removedLaw p law n).real {x | t < |(traceResolvent x E η).im -
      ∫ y, (traceResolvent y E η).im ∂removedLaw p law n|} ≤ _
    rw [removedLaw_eq_pi_map]
    exact (traceResolvent_log_concentration hn (fun _ => μ) E η hη).2
  have hSubset : f ⁻¹' Gᶜ ⊆ Bᶜ ∪ (removedFromPairs p.toRemovalCutoff ⁻¹' U) := by
    intro x hx
    by_contra hOutside
    apply hx
    have hxB : x ∈ B := by
      by_contra h; exact hOutside (Or.inl h)
    have hxU : |(traceResolvent (removedFromPairs p.toRemovalCutoff x) E η).im-m| ≤ t := by
      by_contra! h; exact hOutside (Or.inr h)
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have habs : |(activeTraceResolvent (removedFromPairs p.toRemovalCutoff x) J E η).im -
        (traceResolvent (removedFromPairs p.toRemovalCutoff x) E η).im| ≤
          2*(J.card : ℝ)/((n : ℝ)*η) := by
      rw [abs_sub_comm, ← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (norm_traceResolvent_sub_active_le hn _ J E η hη)
    have hMean : |(activeTraceResolvent (removedFromPairs p.toRemovalCutoff x) J E η).im - m| ≤ ε/2 := by
      refine (abs_sub_le _ _ _).trans ((add_le_add habs hxU).trans ?_)
      exact hErr
    change ε ≤ m at hTraceLo
    change m ≤ ε⁻¹ at hTraceHi
    have hε₀ : ε ≤ 1 := by
      by_contra! h
      have hI : ε⁻¹ ≤ 1 := (inv_le_one₀ hε).2 h.le
      linarith only [hTraceLo,hTraceHi,hI,h]
    have hLo : ε/2 ≤ (activeTraceResolvent (removedFromPairs p.toRemovalCutoff x) J E η).im := by
      linarith only [(abs_le.mp hMean).1, hTraceLo]
    have hHi : (activeTraceResolvent (removedFromPairs p.toRemovalCutoff x) J E η).im ≤ 2/ε := by
      have hI : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₀
      rw [div_eq_mul_inv]
      linarith only [(abs_le.mp hMean).2, hTraceHi, hI, hε₀]
    let A := conditionalMinorCovariance p I i E η (activeRowSplit I i x).2
    change (ε/2)*(n : ℝ) ≤ A.trace ∧ A.trace ≤ (2/ε)*(n : ℝ) ∧ ∀ j, A j j ≤ ℓ⁻¹
    dsimp only [A]
    rw [conditionalMinorCovariance_activeRowSplit]
    refine ⟨?_,?_,?_⟩
    · rw [activeMinorImaginaryMatrix_trace_eq]
      rw [activeTraceResolvent_im_eq_div] at hLo
      exact (le_div_iff₀ hnR).mp hLo
    · rw [activeMinorImaginaryMatrix_trace_eq]
      rw [activeTraceResolvent_im_eq_div] at hHi
      exact (div_le_iff₀ hnR).mp hHi
    · intro j
      have hxC := (Set.mem_iInter.mp (Set.mem_iInter.mp hxB ⟨J,rfl⟩)) j
      exact (Complex.im_le_norm _).trans
        (norm_activePivotResolvent_le_of_cavity_good p x J j E η ℓ hη hℓ hxC)
  change M.real Gᶜ ≤ P.real Bᶜ + _
  rw [← hF.map_eq, map_measureReal_apply hF.measurable hmG.compl]
  refine (measureReal_mono hSubset).trans ((measureReal_union_le _ _).trans ?_)
  rw [← map_measureReal_apply hR.measurable hmU, hR.map_eq]
  exact add_le_add le_rfl hU

end LevyProbe
