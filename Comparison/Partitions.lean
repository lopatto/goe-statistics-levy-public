module

public import Reduction.Transfer
import Reduction.SpectrumMeasurability
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Data.Fintype.Powerset
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# The ordinary-to-factorial expansion

Apply finite inclusion–exclusion to the events that two index positions are equal.
A set of such equality constraints generates a partition of the positions, and
restricting the test to that partition leaves an ordinary product test.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace LevyProbe

local instance (p : Prop) : Decidable p := Classical.propDecidable p

private abbrev EqualityEdge (k : ℕ) := {e : Fin k × Fin k // e.1 ≠ e.2}

private def Compatible {k : ℕ} {β : Type*} (A : Finset (EqualityEdge k))
    (f : Fin k → β) : Prop :=
  ∀ e ∈ A, f e.val.1 = f e.val.2

private def edgeRelation {k : ℕ} (A : Finset (EqualityEdge k)) (i j : Fin k) : Prop :=
  ∃ e ∈ A, e.val.1 = i ∧ e.val.2 = j

private def edgeSetoid {k : ℕ} (A : Finset (EqualityEdge k)) : Setoid (Fin k) where
  r := Relation.EqvGen (edgeRelation A)
  iseqv := ⟨fun i => Relation.EqvGen.refl i,
    fun h => Relation.EqvGen.symm _ _ h, fun h₁ h₂ => Relation.EqvGen.trans _ _ _ h₁ h₂⟩

private def Components {k : ℕ} (A : Finset (EqualityEdge k)) : Type :=
  Quotient (edgeSetoid A)

private def component {k : ℕ} (A : Finset (EqualityEdge k)) (i : Fin k) : Components A :=
  Quotient.mk (edgeSetoid A) i

private theorem component_surjective {k : ℕ} (A : Finset (EqualityEdge k)) :
    Function.Surjective (component A) :=
  Quotient.mk_surjective

private instance {k : ℕ} (A : Finset (EqualityEdge k)) : Fintype (Components A) := by
  classical
  exact Fintype.ofSurjective (component A) (component_surjective A)

private def componentCount {k : ℕ} (A : Finset (EqualityEdge k)) : ℕ :=
  Fintype.card (Components A)

private def collapse {k : ℕ} (A : Finset (EqualityEdge k)) :
    Fin k → Fin (componentCount A) :=
  Fintype.equivFin (Components A) ∘ component A

private theorem collapse_surjective {k : ℕ} (A : Finset (EqualityEdge k)) :
    Function.Surjective (collapse A) :=
  (Fintype.equivFin (Components A)).surjective.comp (component_surjective A)

private theorem componentCount_bounds {k : ℕ} (hk : 0 < k) (A : Finset (EqualityEdge k)) :
    0 < componentCount A ∧ componentCount A ≤ k := by
  constructor
  · exact Fintype.card_pos_iff.mpr ⟨component A ⟨0, hk⟩⟩
  · simpa only [componentCount, Fintype.card_fin] using
      Fintype.card_le_of_surjective (component A) (component_surjective A)

private theorem Compatible.respects {k : ℕ} {β : Type*}
    {A : Finset (EqualityEdge k)} {f : Fin k → β} (hf : Compatible A f)
    {i j : Fin k} (h : edgeSetoid A |>.r i j) : f i = f j := by
  change Relation.EqvGen (edgeRelation A) i j at h
  induction h with
  | rel _ _ h =>
    obtain ⟨e, he, rfl, rfl⟩ := h
    exact hf e he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem collapse_eq_of_mem {k : ℕ} {A : Finset (EqualityEdge k)}
    {e : EqualityEdge k} (he : e ∈ A) : collapse A e.val.1 = collapse A e.val.2 := by
  apply congrArg (Fintype.equivFin (Components A))
  exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩)


private def componentLift {k : ℕ} {A : Finset (EqualityEdge k)} {β : Type*}
    (f : {f : Fin k → β // Compatible A f}) : Components A → β :=
  Quotient.lift f.val (fun _ _ h => f.property.respects h)

private theorem componentLift_component {k : ℕ} {A : Finset (EqualityEdge k)} {β : Type*}
    (f : {f : Fin k → β // Compatible A f}) (i : Fin k) :
    componentLift f (component A i) = f.val i := rfl

private def compatibleEquiv {k : ℕ} (A : Finset (EqualityEdge k)) (β : Type*) :
    {f : Fin k → β // Compatible A f} ≃ (Fin (componentCount A) → β) where
  toFun f := componentLift f ∘ (Fintype.equivFin (Components A)).symm
  invFun f := ⟨f ∘ collapse A, fun _ he => congrArg f (collapse_eq_of_mem he)⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    change componentLift f ((Fintype.equivFin (Components A)).symm
      ((Fintype.equivFin (Components A)) (component A i))) = f.val i
    rw [Equiv.symm_apply_apply, componentLift_component]
  right_inv f := by
    funext j
    obtain ⟨i, rfl⟩ := collapse_surjective A j
    change componentLift (⟨f ∘ collapse A, fun _ he => congrArg f (collapse_eq_of_mem he)⟩)
      ((Fintype.equivFin (Components A)).symm
        ((Fintype.equivFin (Components A)) (component A i))) = f (collapse A i)
    rw [Equiv.symm_apply_apply, componentLift_component]
    rfl

private theorem compatibleEquiv_apply_collapse {k : ℕ} {β : Type*}
    (A : Finset (EqualityEdge k)) (f : {f : Fin k → β // Compatible A f}) (i : Fin k) :
    compatibleEquiv A β f (collapse A i) = f.val i :=
  congrFun (congrArg Subtype.val ((compatibleEquiv A β).symm_apply_apply f)) i

private def indicator (p : Prop) : ℝ := if p then 1 else 0

private def equalIndicator {k : ℕ} {β : Type*} (f : Fin k → β) (e : EqualityEdge k) : ℝ := by
  classical
  exact if f e.val.1 = f e.val.2 then 1 else 0

private theorem prod_equalIndicator {k : ℕ} {β : Type*} (A : Finset (EqualityEdge k))
    (f : Fin k → β) :
    (∏ e ∈ A, equalIndicator f e) = indicator (Compatible A f) := by
  classical
  by_cases hf : Compatible A f
  · rw [indicator, ite_eq_left hf]
    exact Finset.prod_eq_one fun e he => ite_eq_left (hf e he)
  · rw [indicator, ite_eq_right hf]
    simp only [Compatible, not_forall] at hf
    obtain ⟨e, he, hne⟩ := hf
    exact Finset.prod_eq_zero he (ite_eq_right hne)

private theorem prod_nonEqualIndicator {k : ℕ} {β : Type*} (f : Fin k → β) :
    (∏ e : EqualityEdge k, (1 - equalIndicator f e)) =
      indicator (Function.Injective f) := by
  classical
  by_cases hf : Function.Injective f
  · rw [indicator, ite_eq_left hf]
    exact Finset.prod_eq_one fun e _ => by
      have hne : f e.val.1 ≠ f e.val.2 := fun h => e.property (hf h)
      simp [equalIndicator, hne]
  · rw [indicator, ite_eq_right hf]
    simp only [Function.Injective, not_forall, exists_prop] at hf
    obtain ⟨i, j, hf, hne⟩ := hf
    let e : EqualityEdge k := ⟨(i, j), hne⟩
    apply Finset.prod_eq_zero (i := e) (Finset.mem_univ e)
    simp [equalIndicator, e, hf]

private theorem distinct_indicator_expansion {k : ℕ} {β : Type*} (f : Fin k → β) :
    indicator (Function.Injective f) =
      ∑ A : Finset (EqualityEdge k), (-1 : ℝ) ^ A.card *
        indicator (Compatible A f) := by
  classical
  rw [← prod_nonEqualIndicator]
  have h := Finset.prod_sub (fun _ : EqualityEdge k => (1 : ℝ)) (equalIndicator f) Finset.univ
  simpa only [Finset.powerset_univ, Finset.prod_const_one, mul_one, prod_equalIndicator] using h


private def embeddingEquiv (α β : Type*) :
    (α ↪ β) ≃ {f : α → β // Function.Injective f} where
  toFun f := ⟨f, f.injective⟩
  invFun f := ⟨f.val, f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem sum_injections {n k : ℕ} (f : (Fin k → Fin n) → ℝ) :
    (∑ ι : Fin k ↪ Fin n, f ι) =
      ∑ js : Fin k → Fin n, if Function.Injective js then f js else 0 := by
  classical
  calc
    _ = ∑ js : {g : Fin k → Fin n // Function.Injective g}, f js.val :=
      (embeddingEquiv (Fin k) (Fin n)).sum_comp (fun js => f js.val)
    _ = _ := by
      rw [← Finset.sum_filter]
      symm
      exact Finset.sum_subtype _ (by simp) f

private theorem sum_compatible {n k : ℕ} (A : Finset (EqualityEdge k))
    (f : (Fin k → Fin n) → ℝ) :
    (∑ js : Fin k → Fin n, if Compatible A js then f js else 0) =
      ∑ js : Fin (componentCount A) → Fin n, f (js ∘ collapse A) := by
  classical
  calc
    _ = ∑ js : {g : Fin k → Fin n // Compatible A g}, f js.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) f
    _ = _ := ((compatibleEquiv A (Fin n)).symm.sum_comp (fun js => f js.val)).symm

private theorem sum_factorial_partition {n k : ℕ} (f : (Fin k → Fin n) → ℝ) :
    (∑ ι : Fin k ↪ Fin n, f ι) =
      ∑ A : Finset (EqualityEdge k), (-1 : ℝ) ^ A.card *
        ∑ js : Fin (componentCount A) → Fin n, f (js ∘ collapse A) := by
  classical
  rw [sum_injections]
  calc
    _ = ∑ js : Fin k → Fin n, f js * indicator (Function.Injective js) :=
      Finset.sum_congr rfl fun js _ => by by_cases h : Function.Injective js <;> simp [indicator, h]
    _ = ∑ js : Fin k → Fin n, ∑ A : Finset (EqualityEdge k),
        (-1 : ℝ) ^ A.card * (if Compatible A js then f js else 0) := by
      apply Finset.sum_congr rfl
      intro js _
      rw [distinct_indicator_expansion, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      by_cases h : Compatible A js <;> simp [indicator, h, mul_comm]
    _ = ∑ A : Finset (EqualityEdge k), ∑ js : Fin k → Fin n,
        (-1 : ℝ) ^ A.card * (if Compatible A js then f js else 0) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A _
      rw [← Finset.mul_sum, sum_compatible]

private def repeatCoordinates {k m : ℕ} (r : Fin k → Fin m) :
    (Fin m → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (r i)

private theorem repeatCoordinates_compact {k m : ℕ} {r : Fin k → Fin m}
    (hr : Function.Surjective r) {F : (Fin k → ℝ) → ℝ} (hFc : HasCompactSupport F) :
    HasCompactSupport (F ∘ repeatCoordinates r) := by
  classical
  let representative : Fin m → Fin k := Function.surjInv hr
  have hrep : Function.RightInverse representative r := Function.rightInverse_surjInv hr
  let C : Set (Fin m → ℝ) := repeatCoordinates representative '' tsupport F
  have hC : IsCompact C := hFc.image (repeatCoordinates representative).continuous
  apply hC.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hC.isClosed
  intro x hx
  refine ⟨repeatCoordinates r x, subset_closure hx, ?_⟩
  funext j
  change x (r (representative j)) = x j
  rw [hrep j]


/-- The `gtestimate` partition step: expand the ordered factorial sum into ordinary
products of smooth compactly supported tests, preserving repeated eigenvalues with
distinct indices. The finite collection of tests depends on the original test,
and is independent of the matrix size and law. -/
theorem partitionExpansion : PartitionExpansion := by
  intro k hk F hF hFc
  classical
  let L := Fintype.card (Finset (EqualityEdge k))
  let e : Fin L ≃ Finset (EqualityEdge k) := (Fintype.equivFin _).symm
  refine ⟨L, fun j => componentCount (e j), fun j => (-1 : ℝ) ^ (e j).card,
    fun j => F ∘ repeatCoordinates (collapse (e j)), ?_, ?_⟩
  · intro j
    obtain ⟨hpos, hle⟩ := componentCount_bounds hk (e j)
    exact ⟨hpos, hle, hF.comp (repeatCoordinates _).contDiff,
      repeatCoordinates_compact (collapse_surjective _) hFc⟩
  · intro n law hLaw E ρ
    have lawProb : IsProbabilityMeasure law := hLaw
    obtain ⟨M, hM⟩ := hFc.exists_bound_of_continuous hF.continuous
    have hscale : Continuous (fun a : Fin k → ℝ =>
        fun i => (n : ℝ) * ρ * (a i - E)) :=
      continuous_pi fun i =>
        continuous_const.mul ((continuous_apply i).sub continuous_const)
    have hmeasScale : Measurable (fun a : Fin k → ℝ =>
        F (fun i => (n : ℝ) * ρ * (a i - E))) := (hF.continuous.comp hscale).measurable
    unfold factorialTest
    rw [integral_correlation law _ hmeasScale
      (fun a => hM (fun i => (n : ℝ) * ρ * (a i - E)))]
    let unfolded (x : UpperEntries n) (i : Fin n) := (n : ℝ) * ρ * (eigenvalue x i - E)
    let f (A : Finset (EqualityEdge k)) (x : UpperEntries n) : ℝ :=
      ∑ js : Fin (componentCount A) → Fin n, F (unfolded x ∘ js ∘ collapse A)
    have hfint (A : Finset (EqualityEdge k)) :
        Integrable (fun x => (-1 : ℝ) ^ A.card * f A x) law := by
      apply Integrable.const_mul
      apply integrable_finsetSum
      intro js _
      have hmeas : Measurable (fun x : UpperEntries n =>
          F (unfolded x ∘ js ∘ collapse A)) :=
        hF.continuous.measurable.comp (Measurable.of_eval fun i =>
          measurable_const.mul ((measurable_eigenvalue _).sub measurable_const))
      exact (integrable_const M).mono' hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => hM (unfolded x ∘ js ∘ collapse A))
    have hx (x : UpperEntries n) :
        (∑ ι : Fin k ↪ Fin n, F (unfolded x ∘ ι)) =
          ∑ A : Finset (EqualityEdge k), (-1 : ℝ) ^ A.card * f A x :=
      sum_factorial_partition (fun js => F (unfolded x ∘ js))
    change (∫ x, ∑ ι : Fin k ↪ Fin n, F (unfolded x ∘ ι) ∂law) = _
    simp_rw [hx]
    rw [integral_finsetSum _ (fun A _ => hfint A)]
    simp only [integral_const_mul]
    exact (e.sum_comp (fun A => (-1 : ℝ) ^ A.card * ∫ x, f A x ∂law)).symm


end LevyProbe
