module

public import Gaussian.GOESignedVandermonde

/-! Increasing two-block shuffles correspond to subsets of the first block's size. -/

@[expose] public section

noncomputable section

open Equiv Set Set.powersetCard

namespace LevyProbe

/-- A permutation that preserves the increasing order within each of its two source blocks. -/
def IsIncreasingShuffle {m n : ℕ} (σ : Perm (Fin (m + n))) : Prop :=
  StrictMono (σ ∘ Fin.castAdd n) ∧ StrictMono (σ ∘ Fin.natAdd m)

/-- Count the increasing shuffles of the coordinate ranges of sizes `m` and `n`. -/
def IncreasingShuffle (m n : ℕ) := {σ : Perm (Fin (m + n)) // IsIncreasingShuffle (m := m) (n := n) σ}

instance {m n : ℕ} : Fintype (IncreasingShuffle m n) := by
  classical
  unfold IncreasingShuffle
  infer_instance

/-- The increasing shuffle whose first block occupies the selected positions. -/
def shuffleFromSubset {m n : ℕ} (s : powersetCard (Fin (m + n)) m) : IncreasingShuffle m n := by
  let t := powersetCard.compl (by simp [Nat.add_comm] : n + m = Fintype.card (Fin (m+n))) s
  have hcard : s.valᶜ.card = n := t.prop
  let e := finSumEquivOfFinset s.prop hcard
  refine ⟨finSumFinEquiv.symm.trans e, ?_⟩
  have hl (i : Fin m) : (finSumFinEquiv.symm.trans e) (Fin.castAdd n i) = s.val.orderEmbOfFin s.prop i := by
    rw [Equiv.trans_apply, ← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
    exact finSumEquivOfFinset_inl s.prop hcard i
  have hr (j : Fin n) : (finSumFinEquiv.symm.trans e) (Fin.natAdd m j) = s.valᶜ.orderEmbOfFin hcard j := by
    rw [Equiv.trans_apply, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
    exact finSumEquivOfFinset_inr s.prop hcard j
  exact ⟨fun i j hij => by simpa only [Function.comp_apply, hl] using (s.val.orderEmbOfFin s.prop).strictMono hij,
    fun i j hij => by simpa only [Function.comp_apply, hr] using (s.valᶜ.orderEmbOfFin hcard).strictMono hij⟩

private theorem shuffleFromSubset_left {m n : ℕ} (s : powersetCard (Fin (m+n)) m) (i : Fin m) :
    (shuffleFromSubset s).val (Fin.castAdd n i) = ofFinEmbEquiv.symm s i := by
  unfold shuffleFromSubset
  rw [Equiv.trans_apply, ← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
  rfl

private theorem shuffleFromSubset_right {m n : ℕ} (s : powersetCard (Fin (m+n)) m) (j : Fin n) :
    (shuffleFromSubset s).val (Fin.natAdd m j) =
      ofFinEmbEquiv.symm (powersetCard.compl (by simp [Nat.add_comm] : n + m = Fintype.card (Fin (m+n))) s) j := by
  unfold shuffleFromSubset
  rw [Equiv.trans_apply, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
  rfl

/-- The selected coordinates in the first block of an increasing shuffle. -/
def shuffleLeftSubset {m n : ℕ} (σ : IncreasingShuffle m n) : powersetCard (Fin (m+n)) m :=
  ofFinEmbEquiv (OrderEmbedding.ofStrictMono _ σ.property.1)

/-- The increasing parametrization of the selected first-block positions recovers the shuffle. -/
theorem ofFinEmbEquiv_symm_shuffleLeftSubset {m n : ℕ} (σ : IncreasingShuffle m n) (i : Fin m) :
    ofFinEmbEquiv.symm (shuffleLeftSubset σ) i = σ.val (Fin.castAdd n i) := by
  rw [shuffleLeftSubset, Equiv.symm_apply_apply]
  rfl

/-- The increasing parametrization of the complementary positions recovers the second block. -/
theorem ofFinEmbEquiv_symm_shuffleLeftSubset_compl {m n : ℕ} (σ : IncreasingShuffle m n) (j : Fin n) :
    ofFinEmbEquiv.symm (powersetCard.compl (by simp [Nat.add_comm] :
      n + m = Fintype.card (Fin (m+n))) (shuffleLeftSubset σ)) j = σ.val (Fin.natAdd m j) := by
  let s := shuffleLeftSubset σ
  let t := powersetCard.compl (by simp [Nat.add_comm] : n + m = Fintype.card (Fin (m+n))) s
  have ht (i : Fin n) : σ.val (Fin.natAdd m i) ∈ t.val := by
    rw [powersetCard.coe_compl, Finset.mem_compl]
    intro hi
    have hr : σ.val (Fin.natAdd m i) ∈ range (ofFinEmbEquiv.symm s) :=
      (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mpr hi
    obtain ⟨k, hk⟩ := hr
    have hiEq : Fin.castAdd n k = Fin.natAdd m i := σ.val.injective ((ofFinEmbEquiv_symm_shuffleLeftSubset σ k).symm.trans hk)
    have hv := congrArg (fun p : Fin (m+n) => p.val) hiEq
    have hk' := k.isLt
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  have h := Finset.orderEmbOfFin_unique t.prop ht σ.property.2
  exact (congrFun h j).symm

/-- The two-block shuffle equivalence, indexed by the selected subset. -/
def increasingShuffleEquiv {m n : ℕ} : IncreasingShuffle m n ≃ powersetCard (Fin (m+n)) m where
  toFun := shuffleLeftSubset
  invFun := shuffleFromSubset
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      exact (shuffleFromSubset_left _ _).trans (ofFinEmbEquiv_symm_shuffleLeftSubset σ j)
    · intro j
      exact (shuffleFromSubset_right _ _).trans (ofFinEmbEquiv_symm_shuffleLeftSubset_compl σ j)
  right_inv s := by
    apply ofFinEmbEquiv.symm.injective
    apply RelEmbedding.ext
    intro i
    exact (ofFinEmbEquiv_symm_shuffleLeftSubset (shuffleFromSubset s) i).trans (shuffleFromSubset_left s i)

end LevyProbe
