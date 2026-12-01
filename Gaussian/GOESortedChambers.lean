module

public import Rigidity.Flow.Chamber
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Data.Fin.Tuple.Sort

/-! Sorting finitely many coordinates by disjoint chambers and transporting weighted volume. -/

@[expose] public section

noncomputable section

open Equiv Filter MeasureTheory Set
open scoped BigOperators ENNReal Function

namespace LevyProbe

private abbrev Tuple (n : ℕ) := Fin n → ℝ

/-- The open chamber on which a fixed coordinate permutation puts entries in increasing order. -/
def permutationChamber {n : ℕ} (σ : Perm (Fin n)) : Set (Fin n → ℝ) :=
  {x | StrictMono (x ∘ σ)}

private theorem continuous_permTuple {n : ℕ} (σ : Perm (Fin n)) : Continuous (fun x : Tuple n => x ∘ σ) :=
  continuous_pi fun j => continuous_apply (σ j)

private theorem measurableSet_permutationChamber {n : ℕ} (σ : Perm (Fin n)) :
    MeasurableSet (permutationChamber σ) :=
  ((Rigidity.isOpen_chamber n).preimage (continuous_permTuple σ)).measurableSet

private theorem permutationChamber_injective {n : ℕ} {σ : Perm (Fin n)} {x : Tuple n}
    (hx : x ∈ permutationChamber σ) : Function.Injective x := by
  have h : StrictMono (x ∘ σ) := hx
  intro i j he
  have he' : (x ∘ σ) (σ.symm i) = (x ∘ σ) (σ.symm j) := by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using he
  exact σ.symm.injective (h.injective he')

private theorem permutationChamber_perm_eq {n : ℕ} {σ τ : Perm (Fin n)} {x : Tuple n}
    (hσ : x ∈ permutationChamber σ) (hτ : x ∈ permutationChamber τ) : σ = τ := by
  have hx := permutationChamber_injective hσ
  have h₁ : StrictMono (x ∘ σ) := hσ
  have h₂ : StrictMono (x ∘ τ) := hτ
  have hRange (π : Perm (Fin n)) : range (x ∘ π) = range x := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨π i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨π.symm i, by simp⟩
  have hEq := (h₁.range_inj_of_wellFoundedLT h₂).mp ((hRange σ).trans (hRange τ).symm)
  apply Equiv.ext
  intro i
  exact hx (congrFun hEq i)

private theorem pairwise_disjoint_permutationChamber (n : ℕ) :
    Pairwise (Disjoint on (permutationChamber (n := n))) := by
  intro σ τ hne
  exact Set.disjoint_left.mpr fun _ hσ hτ => hne (permutationChamber_perm_eq hσ hτ)

private theorem iUnion_permutationChamber (n : ℕ) :
    (⋃ σ : Perm (Fin n), permutationChamber σ) = {x | Function.Injective x} := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨σ, hx⟩
    exact permutationChamber_injective hx
  · intro h
    exact ⟨_root_.Tuple.sort x, (_root_.Tuple.monotone_sort x).strictMono_of_injective (h.comp (_root_.Tuple.sort x).injective)⟩

private theorem volume_eq_zero_coordinate_tie {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    (volume : Measure (Tuple n)) {x | x i = x j} = 0 := by
  let Ai : Tuple n →ₗ[ℝ] ℝ := LinearMap.proj i
  let Aj : Tuple n →ₗ[ℝ] ℝ := LinearMap.proj j
  let A := Ai - Aj
  have hKer : (A.ker : Set (Tuple n)) = {x | x i = x j} := by
    ext x
    simp [A, Ai, Aj, sub_eq_zero]
  have hTop : A.ker ≠ ⊤ := by
    intro hAll
    have hMem : (Pi.single i (1 : ℝ)) ∈ A.ker := hAll.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hMem
    have hval : A (Pi.single i (1 : ℝ)) = 1 := by simp [A, Ai, Aj, Pi.single_eq_of_ne h.symm]
    rw [hval] at hMem
    exact one_ne_zero hMem
  rw [← hKer]
  exact Measure.addHaar_submodule volume A.ker hTop

/-- Lebesgue almost every tuple has distinct coordinates. -/
theorem ae_injective_tuple_volume (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), Function.Injective x := by
  have h : ∀ᵐ x ∂(volume : Measure (Tuple n)), ∀ i j : Fin n, x i = x j → i = j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases ho : i = j
    · exact Eventually.of_forall fun _ _ => ho
    · rw [ae_iff]
      simpa [ho] using volume_eq_zero_coordinate_tie ho
  exact h.mono fun _ hx _ _ hEq => hx _ _ hEq

/-- The increasing order for a tuple with distinct coordinates, with zero value on collision sets. -/
def sortDistinctTuple {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  ∑ σ : Perm (Fin n), (permutationChamber σ).indicator (fun x : Fin n → ℝ => x ∘ σ) x

/-- On the open permutation chamber, sorting is just that coordinate permutation. -/
theorem sortDistinctTuple_eq_of_mem {n : ℕ} {x : Fin n → ℝ} {σ : Perm (Fin n)}
    (hx : x ∈ permutationChamber σ) : sortDistinctTuple x = x ∘ σ := by
  classical
  unfold sortDistinctTuple
  rw [Finset.sum_eq_single σ]
  · rw [Set.indicator_of_mem hx]
  · intro τ _ ht
    exact Set.indicator_of_notMem (fun ht' => ht (permutationChamber_perm_eq ht' hx)) _
  · simp

/-- The finite chamber sorting operation is Borel measurable. -/
theorem measurable_sortDistinctTuple (n : ℕ) : Measurable (sortDistinctTuple (n := n)) := by
  unfold sortDistinctTuple
  apply Finset.measurable_sum
  intro σ _
  exact (continuous_permTuple σ).measurable.indicator (measurableSet_permutationChamber σ)

private def tupleReindex {n : ℕ} (σ : Perm (Fin n)) : Tuple n ≃ᵐ Tuple n :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm

private theorem tupleReindex_apply {n : ℕ} (σ : Perm (Fin n)) (x : Tuple n) : tupleReindex σ x = x ∘ σ := by
  funext i
  simpa only [tupleReindex, Function.comp_apply, Equiv.symm_apply_apply] using
    MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ => ℝ) x (σ i)

private theorem measurePreserving_tupleReindex {n : ℕ} (σ : Perm (Fin n)) :
    MeasurePreserving (tupleReindex σ) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm

/-- Change variables on the open permutation chambers. The ordered density sums the
unfolded density over every permutation of the ordered tuple. -/
theorem lintegral_sortDistinctTuple_mul {n : ℕ} {f G : (Fin n → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (hG : Measurable G) :
    (∫⁻ x, G (sortDistinctTuple x) * f x) =
      ∫⁻ z in Rigidity.chamber n, G z * ∑ σ : Perm (Fin n), f (z ∘ σ.symm) := by
  let S := Rigidity.chamber n
  have hS : MeasurableSet S := (Rigidity.isOpen_chamber n).measurableSet
  have hpart : (volume : Measure (Tuple n)).restrict (⋃ σ : Perm (Fin n), permutationChamber σ) = volume := by
    rw [iUnion_permutationChamber]
    exact Measure.restrict_eq_self_of_ae_mem (ae_injective_tuple_volume n)
  have hOne (σ : Perm (Fin n)) :
      (∫⁻ x in permutationChamber σ, G (sortDistinctTuple x) * f x) =
        ∫⁻ z in S, G z * f (z ∘ σ.symm) := by
    let e := tupleReindex σ
    have he : e ⁻¹' S = permutationChamber σ := by
      ext x
      simp [e, S, Rigidity.chamber, tupleReindex_apply, permutationChamber]
    have hmp := (measurePreserving_tupleReindex σ).restrict_preimage hS
    change MeasurePreserving e (volume.restrict (e ⁻¹' S)) (volume.restrict S) at hmp
    rw [he] at hmp
    let k (z : Tuple n) := G z * f (z ∘ σ.symm)
    have hk : Measurable k := hG.mul (hf.comp (continuous_permTuple σ.symm).measurable)
    change _ = ∫⁻ z in S, k z
    rw [← hmp.lintegral_comp hk]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_permutationChamber σ)] with x hx
    rw [sortDistinctTuple_eq_of_mem hx, show e x = x ∘ σ from tupleReindex_apply σ x]
    simp [k, Function.comp_assoc]
  conv_lhs => rw [← hpart]
  rw [lintegral_iUnion measurableSet_permutationChamber (pairwise_disjoint_permutationChamber n), tsum_fintype]
  simp_rw [hOne, Finset.mul_sum]
  exact (lintegral_finsetSum (μ := volume.restrict S) Finset.univ
    (f := fun (σ : Perm (Fin n)) z => G z * f (z ∘ σ.symm))
    (fun σ _ => hG.mul (hf.comp (continuous_permTuple σ.symm).measurable))).symm

end LevyProbe
