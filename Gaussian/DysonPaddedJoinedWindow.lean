module

public import Gaussian.DysonPaddedGhostRanks
public import Gaussian.DysonPaddedBlockDrift
public import Gaussian.ShortRangeRankTimeProjection

/-! Joining the native and ghost paths into the padded coordinate window. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- Native ranks and ordered ghost ranks partition the padded index set. -/
def dysonPaddedRankEquiv {n : ℕ} (center : Fin (n+1)) : Fin (n+1) ⊕ Fin n ≃ Fin (2*n+1) := by
  let f : Fin (n+1) ⊕ Fin n → Fin (2*n+1) :=
    Sum.elim (dysonPaddedRank center) (dysonPaddedGhostRank center)
  have hNative (i : Fin (n+1)) : dysonPaddedRank center i ∈ dysonPaddedNativeRanks center :=
    (mem_dysonPaddedNativeRanks _ _).2 ⟨i,rfl⟩
  have hGhost (j : Fin n) : dysonPaddedGhostRank center j ∉ dysonPaddedNativeRanks center := by
    have h : dysonPaddedGhostRank center j ∈ range (dysonPaddedGhostRank center) := ⟨j,rfl⟩
    rwa [range_dysonPaddedGhostRank] at h
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl ((dysonPaddedRank center).injective h)
    · change dysonPaddedRank center i = dysonPaddedGhostRank center j at h
      exact ((hGhost j) (h ▸ hNative i)).elim
    · change dysonPaddedGhostRank center i = dysonPaddedRank center j at h
      exact ((hGhost i) (h.symm ▸ hNative j)).elim
    · exact congrArg Sum.inr ((dysonPaddedGhostRank center).injective h)
  · intro j
    by_cases hj : j ∈ dysonPaddedNativeRanks center
    · obtain ⟨i,hi⟩ := (mem_dysonPaddedNativeRanks _ _).1 hj
      exact ⟨Sum.inl i,hi⟩
    · have h : j ∈ range (dysonPaddedGhostRank center) := by rwa [range_dysonPaddedGhostRank]
      obtain ⟨i,hi⟩ := h
      exact ⟨Sum.inr i,hi⟩

@[simp] theorem dysonPaddedRankEquiv_native {n : ℕ} (center : Fin (n+1)) (i : Fin (n+1)) :
    dysonPaddedRankEquiv center (.inl i) = dysonPaddedRank center i := rfl

@[simp] theorem dysonPaddedRankEquiv_ghost {n : ℕ} (center : Fin (n+1)) (i : Fin n) :
    dysonPaddedRankEquiv center (.inr i) = dysonPaddedGhostRank center i := rfl

/-- Join the two continuous blocks in their common rank ordering. -/
def dysonPaddedJoinWindow {n : ℕ} {T : ℝ} (center : Fin (n+1))
    (X : DysonWindowPath (n+1) T) (Y : DysonWindowPath n T) : DysonWindowPath (2*n+1) T :=
  dysonWindowPack (2*n+1) T fun i => Sum.elim (fun j => dysonWindowCoordinate j X)
    (fun j => dysonWindowCoordinate j Y) ((dysonPaddedRankEquiv center).symm i)

theorem continuous_dysonPaddedJoinWindow {n : ℕ} {T : ℝ} (center : Fin (n+1)) :
    Continuous (fun p : DysonWindowPath (n+1) T × DysonWindowPath n T =>
      dysonPaddedJoinWindow center p.1 p.2) := by
  apply (dysonWindowPack (2*n+1) T).continuous.comp
  apply continuous_pi
  intro i
  cases h : (dysonPaddedRankEquiv center).symm i with
  | inl j =>
      simpa only [h,Sum.elim_inl,Function.comp_def] using (dysonWindowCoordinate (T:=T) j).continuous.comp continuous_fst
  | inr j =>
      simpa only [h,Sum.elim_inr,Function.comp_def] using (dysonWindowCoordinate (T:=T) j).continuous.comp continuous_snd

@[simp] theorem dysonPaddedJoinWindow_native {n : ℕ} {T : ℝ} (center : Fin (n+1))
    (X : DysonWindowPath (n+1) T) (Y : DysonWindowPath n T) (t : Icc (0:ℝ) T) (i : Fin (n+1)) :
    dysonPaddedJoinWindow center X Y t (dysonPaddedRank center i) = X t i := by
  have he : (dysonPaddedRankEquiv center).symm (dysonPaddedRank center i) = Sum.inl i :=
    (dysonPaddedRankEquiv center).symm_apply_apply (Sum.inl i)
  change (Sum.elim (fun j => dysonWindowCoordinate j X) (fun j => dysonWindowCoordinate j Y)
    ((dysonPaddedRankEquiv center).symm (dysonPaddedRank center i))) t = X t i
  rw [he]
  rfl

@[simp] theorem dysonPaddedJoinWindow_ghost {n : ℕ} {T : ℝ} (center : Fin (n+1))
    (X : DysonWindowPath (n+1) T) (Y : DysonWindowPath n T) (t : Icc (0:ℝ) T) (i : Fin n) :
    dysonPaddedJoinWindow center X Y t (dysonPaddedGhostRank center i) = Y t i := by
  have he : (dysonPaddedRankEquiv center).symm (dysonPaddedGhostRank center i) = Sum.inr i :=
    (dysonPaddedRankEquiv center).symm_apply_apply (Sum.inr i)
  change (Sum.elim (fun j => dysonWindowCoordinate j X) (fun j => dysonWindowCoordinate j Y)
    ((dysonPaddedRankEquiv center).symm (dysonPaddedGhostRank center i))) t = Y t i
  rw [he]
  rfl

private theorem map_erase_eq_separatedBlockNeighbors {n m : ℕ}
    (e : Fin n ↪ Fin m) (s : Finset (Fin m)) {i : Fin n} (hRange : ∀ j, j ∈ range e ↔ (j ∈ s ↔ e i ∈ s)) :
    (Finset.univ.erase i).map e = dysonSeparatedBlockNeighbors s (e i) := by
  ext j
  simp only [dysonSeparatedBlockNeighbors,Finset.mem_map,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨fun h => hk (e.injective h),(hRange _).1 ⟨k,rfl⟩⟩
  · rintro ⟨hj,hblock⟩
    obtain ⟨k,rfl⟩ := (hRange j).2 hblock
    exact ⟨k,fun h => hj (congrArg e h),rfl⟩

/-- Lift the native interaction set through the exact order embedding. -/
theorem dysonSeparatedBlockNeighbors_native {n : ℕ} (center : Fin (n+1)) (i : Fin (n+1)) :
    dysonSeparatedBlockNeighbors (dysonPaddedNativeRanks center) (dysonPaddedRank center i) =
      (Finset.univ.erase i).map (dysonPaddedRank center).toEmbedding := by
  symm
  apply map_erase_eq_separatedBlockNeighbors
  have hi : dysonPaddedRank center i ∈ dysonPaddedNativeRanks center :=
    (mem_dysonPaddedNativeRanks _ _).2 ⟨i,rfl⟩
  intro j
  change j ∈ range (dysonPaddedRank center) ↔
    (j ∈ dysonPaddedNativeRanks center ↔ dysonPaddedRank center i ∈ dysonPaddedNativeRanks center)
  rw [← mem_dysonPaddedNativeRanks]
  exact ⟨fun h => ⟨fun _ => hi,fun _ => h⟩,fun h => h.2 hi⟩

/-- The ghost mask contains exactly the other ghost ranks for these rows. -/
theorem dysonSeparatedBlockNeighbors_ghost {n : ℕ} (center : Fin (n+1)) (i : Fin n) :
    dysonSeparatedBlockNeighbors (dysonPaddedNativeRanks center) (dysonPaddedGhostRank center i) =
      (Finset.univ.erase i).map (dysonPaddedGhostRank center).toEmbedding := by
  symm
  apply map_erase_eq_separatedBlockNeighbors
  have hi : dysonPaddedGhostRank center i ∉ dysonPaddedNativeRanks center := by
    have h : dysonPaddedGhostRank center i ∈ range (dysonPaddedGhostRank center) := ⟨i,rfl⟩
    rwa [range_dysonPaddedGhostRank] at h
  intro j
  change j ∈ range (dysonPaddedGhostRank center) ↔
    (j ∈ dysonPaddedNativeRanks center ↔ dysonPaddedGhostRank center i ∈ dysonPaddedNativeRanks center)
  rw [range_dysonPaddedGhostRank]
  change (j ∉ dysonPaddedNativeRanks center) ↔ _
  exact ⟨fun h => ⟨fun hj => (h hj).elim,fun hj => (hi hj).elim⟩,fun h hj => hi (h.1 hj)⟩

end LevyProbe
