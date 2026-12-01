module

public import Gaussian.BrownianDyadicEval
public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.Probability.BrownianMotion.Countable
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.HasLaw

/-! Existence of continuous standard Brownian motion from the countable projective law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal

namespace LevyProbe

private theorem hasLaw_brownianDyadicRestriction {S : Set ℝ≥0} (hS : brownianDyadicTimes ⊆ S)
    {P : Measure (brownianDyadicTimes → ℝ)} {Q : Measure (S → ℝ)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ (I : Finset ℝ≥0) (hI : (I:Set ℝ≥0) ⊆ brownianDyadicTimes),
      MeasurePreserving (fun (f : brownianDyadicTimes → ℝ) (i : I) => f ⟨i.val,hI i.property⟩)
        P (BrownianReal.projectiveFamily I))
    (hQ : ∀ (I : Finset ℝ≥0) (hI : (I:Set ℝ≥0) ⊆ S),
      MeasurePreserving (fun (f : S → ℝ) (i : I) => f ⟨i.val,hI i.property⟩)
        Q (BrownianReal.projectiveFamily I)) :
    HasLaw (fun (f : S → ℝ) (t : brownianDyadicTimes) => f ⟨t.val,hS t.property⟩) P Q := by
  let restrict (f : S → ℝ) (t : brownianDyadicTimes) := f ⟨t.val,hS t.property⟩
  have hM : Measurable restrict := Measurable.of_eval fun t => measurable_pi_apply _
  apply (hasLaw_pi_iff_forall_finset_restrict hM.aemeasurable).2
  intro J
  let e : brownianDyadicTimes ↪ ℝ≥0 := ⟨Subtype.val,Subtype.val_injective⟩
  let I := J.map e
  have hI : (I : Set ℝ≥0) ⊆ brownianDyadicTimes := by
    intro t ht
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.1 ht
    exact j.property
  let pull (p : I → ℝ) (j : J) := p ⟨j.val.val,Finset.mem_map.2 ⟨j.val,j.property,rfl⟩⟩
  have hPull : Measurable pull := Measurable.of_eval fun _ => measurable_pi_apply _
  have hP' := (hasLaw_map hPull.aemeasurable).comp (hP I hI).hasLaw
  have hQ' := (hasLaw_map hPull.aemeasurable).comp (hQ I (hI.trans hS)).hasLaw
  exact ⟨hQ'.aemeasurable,hQ'.map_eq.trans hP'.map_eq.symm⟩

/-- An actual continuous Brownian motion exists on the countable dyadic
coordinate law. Enlarging the projective carrier by each finite observation
set identifies every finite-dimensional law of its continuous extension. -/
theorem exists_isBrownianReal_brownianDyadic :
    ∃ P : Measure (brownianDyadicTimes → ℝ), IsProbabilityMeasure P ∧
      IsBrownianReal (fun t f => brownianDyadicExtension (Subset.refl brownianDyadicTimes) f t) P := by
  obtain ⟨P,hProb,hP,hMoment⟩ :=
    TauCeti.exists_measurePreserving_brownianRealProjectiveFamily_isKolmogorovProcess_of_countable
      brownianDyadicTimes
  let _ := hProb
  let D := brownianDyadicTimes
  let hD : brownianDyadicTimes ⊆ D := Subset.refl _
  have hKP : IsKolmogorovProcess (fun (s : D) (f : D → ℝ) => f s) P 4 2 3 := by
    convert hMoment (n:=2) (by decide) using 1 <;> norm_num [Nat.doubleFactorial]
  refine ⟨P,hProb,⟨⟨?_⟩,?_⟩⟩
  · intro I
    let S := D ∪ (I : Set ℝ≥0)
    let hDS : brownianDyadicTimes ⊆ S := subset_union_left
    have hDCount : D.Countable := Set.countable_range _
    let _ : Countable S := (hDCount.union I.finite_toSet.countable).to_subtype
    obtain ⟨Q,hQProb,hQ,hQMoment⟩ :=
      TauCeti.exists_measurePreserving_brownianRealProjectiveFamily_isKolmogorovProcess_of_countable S
    let _ := hQProb
    have hKQ : IsKolmogorovProcess (fun (s : S) (f : S → ℝ) => f s) Q 4 2 3 := by
      convert hQMoment (n:=2) (by decide) using 1 <;> norm_num [Nat.doubleFactorial]
    let restrict (f : S → ℝ) (s : D) := f ⟨s.val,hDS s.property⟩
    have hR : HasLaw restrict P Q := hasLaw_brownianDyadicRestriction hDS hP hQ
    let E (f : D → ℝ) (i : I) := brownianDyadicExtension hD f i.val
    have hE : Measurable E := Measurable.of_eval fun i => measurable_brownianDyadicExtension hD i.val
    have hL : HasLaw (E ∘ restrict) (P.map E) Q := (hasLaw_map hE.aemeasurable).comp hR
    have hIS : (I : Set ℝ≥0) ⊆ S := subset_union_right
    have h₀ := (hQ I hIS).hasLaw
    have hEq : ∀ᵐ f ∂Q, ∀ i : I, brownianDyadicExtension hDS f i.val = f ⟨i.val,hIS i.property⟩ :=
      ae_all_iff.2 fun i => ae_brownianDyadicExtension_eq_eval hDS hKQ ⟨i.val,hIS i.property⟩
    have hKnown : HasLaw (E ∘ restrict) (BrownianReal.projectiveFamily I) Q := h₀.congr (by
      filter_upwards [hEq] with f hf
      funext i
      exact hf i)
    exact ⟨hE.aemeasurable,hL.map_eq.symm.trans hKnown.map_eq⟩
  · filter_upwards [ae_brownianDyadic_edges_bound hD hKP] with f hf
    exact continuous_brownianDyadicExtension_of_edges hD f hf

/-- Independent standard Brownian coordinates exist for every finite
coordinate type, on the corresponding product of the dyadic law. -/
theorem exists_independent_isBrownianReal {ι : Type*} [Fintype ι] :
    ∃ (P : Measure (ι → brownianDyadicTimes → ℝ)) (W : ι → ℝ≥0 → (ι → brownianDyadicTimes → ℝ) → ℝ),
      IsProbabilityMeasure P ∧ (∀ i, IsBrownianReal (W i) P) ∧ iIndepFun (fun i f t => W i t f) P := by
  obtain ⟨P,hP,hB⟩ := exists_isBrownianReal_brownianDyadic
  let _ := hP
  let hD : brownianDyadicTimes ⊆ brownianDyadicTimes := Subset.refl _
  let W (i : ι) (t : ℝ≥0) (f : ι → brownianDyadicTimes → ℝ) := brownianDyadicExtension hD (f i) t
  let P' := Measure.pi fun _ : ι => P
  have hp (i : ι) : MeasurePreserving (fun f : ι → brownianDyadicTimes → ℝ => f i) P' P :=
    measurePreserving_eval (fun _ => P) i
  refine ⟨P',W,inferInstance,?_,?_⟩
  · intro i
    refine ⟨⟨?_⟩,(hp i).quasiMeasurePreserving.ae hB.cont⟩
    intro I
    exact (hB.hasLaw I).fun_comp (hp i).hasLaw
  · have hM : Measurable (fun f : brownianDyadicTimes → ℝ => brownianDyadicExtension hD f) :=
      Measurable.of_eval fun t => measurable_brownianDyadicExtension hD t
    exact (iIndepFun_pi (μ:=fun _ : ι => P) (X:=fun _ => id) (fun _ => aemeasurable_id)).comp
      (fun _ f => brownianDyadicExtension hD f) (fun _ => hM)

end LevyProbe
