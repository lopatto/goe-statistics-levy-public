module

public import Local.MinorConditional

/-! Transfer fixed-minor quadratic-form tails to a pivot of the actual coupled matrix. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace LevyProbe

private theorem measurable_real_quadratic_form {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (A : Ω → Matrix J J ℝ) (v : Ω → J → ℝ)
    (hA : ∀ j k, Measurable fun x => A x j k) (hv : ∀ j, Measurable fun x => v x j) :
    Measurable (fun x => v x ⬝ᵥ (A x *ᵥ v x)) := by
  unfold dotProduct Matrix.mulVec
  exact Finset.measurable_fun_sum _ fun j _ =>
    (hv j).mul (Finset.measurable_fun_sum _ fun k _ => (hA j k).mul (hv k))

/-- `lambda1lambda2`, `lambda3`: condition on the actual complement of a pivot,
then combine the three fixed-minor tail estimates and the exceptional minor event. -/
theorem measureReal_cavityDenominatorsGood_compl_le_of_minor_bounds {α : ℝ}
    (p : Cutoffs α) (law : EntryLaw α) {n : ℕ} (I : Finset (Fin n))
    (i : Fin n) (E η ℓ : ℝ) (hη : η ≠ 0)
    {G : Set ({a : UpperIndex n // ¬ IncidentTo i a} → ℝ × ℝ)} (hG : MeasurableSet G)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m ∈ G,
      let J := ActiveSites (insert i I)
      let A := conditionalMinorCovariance p I i E η m
      let D := Matrix.diagonal (fun j => A j j)
      let removed := Measure.pi (fun _ : J => (scaledEntryLaw law n).map (middlePart ((n : ℝ)^(-p.ν))))
      let stable := Measure.pi (fun _ : J => law.joint.map (stableEntryValue α n))
      removed.real {v | η + v ⬝ᵥ (D *ᵥ v) < ℓ} ≤ C ∧
        stable.real {v | η + v ⬝ᵥ (D *ᵥ v) < ℓ} ≤ C ∧
        removed.real {v | η + v ⬝ᵥ (A *ᵥ v) < ℓ} ≤ C) :
    (coupledUpperPairs law n).real (cavityDenominatorsGood p.toRemovalCutoff I i E η ℓ)ᶜ ≤
      3*C + (Measure.pi fun _ : {a : UpperIndex n // ¬ IncidentTo i a} => law.joint).real Gᶜ := by
  classical
  let _ : IsProbabilityMeasure law.joint := law.probability
  let J := ActiveSites (insert i I)
  let M := {a : UpperIndex n // ¬ IncidentTo i a} → ℝ × ℝ
  let R := J → ℝ × ℝ
  let P := Measure.pi fun _ : J => law.joint
  let Q : Measure M := Measure.pi fun _ => law.joint
  let A (m : M) := conditionalMinorCovariance p I i E η m
  let D (m : M) := Matrix.diagonal (fun j => A m j j)
  let v (r : R) (j : J) := removalEntryValue p.toRemovalCutoff n (r j)
  let w (r : R) (j : J) := stableEntryValue α n (r j)
  let Sr : Set (R × M) := {x | η + v x.1 ⬝ᵥ (D x.2 *ᵥ v x.1) < ℓ}
  let Ss : Set (R × M) := {x | η + w x.1 ⬝ᵥ (D x.2 *ᵥ w x.1) < ℓ}
  let Sf : Set (R × M) := {x | η + v x.1 ⬝ᵥ (A x.2 *ᵥ v x.1) < ℓ}
  have hA (j k : J) : Measurable (fun x : R × M => A x.2 j k) :=
    (measurable_conditionalMinorCovariance_apply p I i E η hη j k).comp measurable_snd
  have hD (j k : J) : Measurable (fun x : R × M => D x.2 j k) := by
    by_cases h : j = k
    · subst k
      simpa [D] using hA j j
    · simp [D, h]
  have hv (j : J) : Measurable (fun x : R × M => v x.1 j) :=
    (measurable_removalEntryValue p.toRemovalCutoff n).comp ((measurable_pi_apply j).comp measurable_fst)
  have hw (j : J) : Measurable (fun x : R × M => w x.1 j) :=
    (measurable_stableEntryValue α n).comp ((measurable_pi_apply j).comp measurable_fst)
  have hSr : MeasurableSet Sr := measurableSet_lt
    ((measurable_real_quadratic_form _ _ hD hv).const_add η) measurable_const
  have hSs : MeasurableSet Ss := measurableSet_lt
    ((measurable_real_quadratic_form _ _ hD hw).const_add η) measurable_const
  have hSf : MeasurableSet Sf := measurableSet_lt
    ((measurable_real_quadratic_form _ _ hA hv).const_add η) measurable_const
  have hSplit : MeasurePreserving (activeRowSplit I i) (coupledUpperPairs law n) (P.prod Q) :=
    measurePreserving_activeRowSplit law.joint I i
  have hEvent : activeRowSplit I i ⁻¹' ((Sr ∪ Ss) ∪ Sf) = (cavityDenominatorsGood p.toRemovalCutoff I i E η ℓ)ᶜ := by
    ext x
    simp only [mem_preimage, mem_union, mem_compl_iff, cavityDenominatorsGood, mem_ofPred_eq,
      cavityDenominator_re_eq, not_and_or, not_le, Sr,Ss,Sf, A,D,v,w]
    rw [activeRemovedCavitySum_im_eq_conditional, activeStableCavitySum_im_eq_conditional,
      activeRemovedCavitySum_sub_error_im_eq_conditional]
    tauto
  rw [← hEvent, ← map_measureReal_apply hSplit.measurable ((hSr.union hSs).union hSf), hSplit.map_eq]
  have hRow (A' : Matrix J J ℝ) (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
      P.real {r | η + (fun j => f (r j)) ⬝ᵥ (A' *ᵥ (fun j => f (r j))) < ℓ} =
        (Measure.pi fun _ : J => law.joint.map f).real {v | η + v ⬝ᵥ (A' *ᵥ v) < ℓ} := by
    have hS : MeasurableSet {v : J → ℝ | η + v ⬝ᵥ (A' *ᵥ v) < ℓ} :=
      measurableSet_lt
        ((measurable_real_quadratic_form (fun _ => A') id (fun _ _ => measurable_const)
          (fun j => measurable_pi_apply j)).const_add η) measurable_const
    exact measureReal_pi_preimage_eq_map_marginal law.joint f hf hS
  refine measureReal_prod_le_of_good_sections P Q ((hSr.union hSs).union hSf) hG
    (by positivity) (fun m hm => ?_)
  have ⟨hr, hs, hf⟩ := h m hm
  have hPr : P.real ((fun r : R => (r,m)) ⁻¹' Sr) ≤ C := by
    change P.real {r | η + v r ⬝ᵥ (D m *ᵥ v r) < ℓ} ≤ C
    rw [hRow _ _ (measurable_removalEntryValue p.toRemovalCutoff n), map_removalEntryValue p.toRemovalCutoff law n]
    exact hr
  have hPs : P.real ((fun r : R => (r,m)) ⁻¹' Ss) ≤ C := by
    change P.real {r | η + w r ⬝ᵥ (D m *ᵥ w r) < ℓ} ≤ C
    rw [hRow _ _ (measurable_stableEntryValue α n)]
    exact hs
  have hPf : P.real ((fun r : R => (r,m)) ⁻¹' Sf) ≤ C := by
    change P.real {r | η + v r ⬝ᵥ (A m *ᵥ v r) < ℓ} ≤ C
    rw [hRow _ _ (measurable_removalEntryValue p.toRemovalCutoff n), map_removalEntryValue p.toRemovalCutoff law n]
    exact hf
  simp only [preimage_union]
  calc
    _ ≤ (P.real ((fun r : R => (r,m)) ⁻¹' Sr) + P.real ((fun r : R => (r,m)) ⁻¹' Ss)) +
        P.real ((fun r : R => (r,m)) ⁻¹' Sf) :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ ≤ C+C+C := add_le_add (add_le_add hPr hPs) hPf
    _ = _ := by ring

end LevyProbe
