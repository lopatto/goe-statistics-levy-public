module

public import Gaussian.DysonPaddedJoinedEquation
public import Gaussian.DysonPaddedGhostSolution
public import Gaussian.DysonPaddedRegularity

/-! Appendix C compares the native ranks and the padded full flow on one signal.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Set
open scoped Interval

namespace LevyProbe

/-- In the joined path each left ghost stays below all native particles,
and each right ghost stays above them. Together with the two block
orderings this implies the whole decoupled path stays in the chamber. -/
theorem strictMono_dysonPaddedJoinWindow_of_ghostBound {n : ℕ} {T : ℝ}
    (center : Fin (n+1)) {outer gap rough deviation : ℝ}
    (hGap : 0 ≤ gap) (hOuter : rough+deviation < outer) (d : Fin (n+1) → ℝ)
    {X : DysonWindowPath (n+1) T} {Y : DysonWindowPath n T} (t : Icc (0:ℝ) T)
    (hX : StrictMono (X t)) (hY : StrictMono (Y t)) (hPos : ‖X t‖ ≤ rough)
    (hGhost : ‖Y t-dysonPaddedStart center outer gap d ∘ dysonPaddedGhostRank center‖ ≤ deviation) :
    StrictMono (dysonPaddedJoinWindow center X Y t) := by
  let e := dysonPaddedRankEquiv center
  have hGhostNot (i : Fin n) : dysonPaddedGhostRank center i ∉ dysonPaddedNativeRanks center := by
    have hr : dysonPaddedGhostRank center i ∈ range (dysonPaddedGhostRank center) := ⟨i,rfl⟩
    rwa [range_dysonPaddedGhostRank] at hr
  have hNativeRank (i : Fin (n+1)) : n-center.val ≤ (dysonPaddedRank center i).val ∧
      (dysonPaddedRank center i).val < n-center.val+(n+1) :=
    (mem_range_dysonPaddedRank_iff _ _).1 ⟨i,rfl⟩
  have hXPos (i : Fin (n+1)) : -rough ≤ X t i ∧ X t i ≤ rough :=
    abs_le.1 ((norm_le_pi_norm (X t) i).trans hPos)
  have hYPos (i : Fin n) :
      -deviation ≤ Y t i-dysonPaddedStart center outer gap d (dysonPaddedGhostRank center i) ∧
      Y t i-dysonPaddedStart center outer gap d (dysonPaddedGhostRank center i) ≤ deviation :=
    abs_le.1 ((norm_le_pi_norm (Y t-dysonPaddedStart center outer gap d ∘ dysonPaddedGhostRank center) i).trans hGhost)
  intro i j hij
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  rcases a with a|a <;> rcases b with b|b
  · change dysonPaddedRank center a < dysonPaddedRank center b at hij
    change dysonPaddedJoinWindow center X Y t (dysonPaddedRank center a) <
      dysonPaddedJoinWindow center X Y t (dysonPaddedRank center b)
    rw [dysonPaddedJoinWindow_native,dysonPaddedJoinWindow_native]
    exact hX ((dysonPaddedRank center).lt_iff_lt.1 hij)
  · change (dysonPaddedRank center a).val < (dysonPaddedGhostRank center b).val at hij
    change dysonPaddedJoinWindow center X Y t (dysonPaddedRank center a) <
      dysonPaddedJoinWindow center X Y t (dysonPaddedGhostRank center b)
    rw [dysonPaddedJoinWindow_native,dysonPaddedJoinWindow_ghost]
    have hR : n-center.val+(n+1) ≤ (dysonPaddedGhostRank center b).val := by
      have h := dysonPaddedGhostRank_side center _ (hGhostNot b)
      have hn := (hNativeRank a).1
      omega
    have hG := le_dysonPaddedStart_right center outer hGap d hR
    linarith only [hOuter,hG,(hXPos a).2,(hYPos b).1]
  · change (dysonPaddedGhostRank center a).val < (dysonPaddedRank center b).val at hij
    change dysonPaddedJoinWindow center X Y t (dysonPaddedGhostRank center a) <
      dysonPaddedJoinWindow center X Y t (dysonPaddedRank center b)
    rw [dysonPaddedJoinWindow_ghost,dysonPaddedJoinWindow_native]
    have hL : (dysonPaddedGhostRank center a).val < n-center.val := by
      have h := dysonPaddedGhostRank_side center _ (hGhostNot a)
      have hn := (hNativeRank b).2
      omega
    have hG := dysonPaddedStart_left_le center outer hGap d hL
    linarith only [hOuter,hG,(hXPos b).1,(hYPos a).2]
  · change dysonPaddedGhostRank center a < dysonPaddedGhostRank center b at hij
    change dysonPaddedJoinWindow center X Y t (dysonPaddedGhostRank center a) <
      dysonPaddedJoinWindow center X Y t (dysonPaddedGhostRank center b)
    rw [dysonPaddedJoinWindow_ghost,dysonPaddedJoinWindow_ghost]
    exact hY ((dysonPaddedGhostRank center).lt_iff_lt.1 hij)

/-- The actual native block stays within the cross-interaction budget
of its padded counterpart, simultaneously at all native ranks and times.
The ghost solution is constructed from the common signal's ghost coordinates. -/
theorem dysonPaddedWindow_native_and_ghost_bounds {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (center : Fin (n+1)) {N outer gap radius noise rough : ℝ}
    (hN : 0 < N) (hRadius : 0 < radius) (hGap : 2*radius < gap) (hWide : gap ≤ 2*outer)
    (hSmall : noise+T*(((n:ℝ)/N)*(gap-2*radius)⁻¹) < radius) (hOuter : rough+radius < outer)
    (d : Fin (n+1) → ℝ) (B : DysonWindowPath (2*n+1) T)
    {X : DysonWindowPath (n+1) T} {Y : DysonWindowPath (2*n+1) T} :
    let i := dysonPaddedRank center
    let j := dysonPaddedGhostRank center
    let B₁ := shortRangeRankTimeProjection (ContinuousMap.id (Icc (0:ℝ) T)) i B
    let B₂ := shortRangeRankTimeProjection (ContinuousMap.id (Icc (0:ℝ) T)) j B
    AdditiveDriftWindowSolves hT (dysonNativeNormalizedRepulsion N) d B₁ X →
    AdditiveDriftWindowSolves hT (dysonNativeNormalizedRepulsion N) (dysonPaddedStart center outer gap d) B Y →
    (∀ t, StrictMono (X t)) → (∀ t, StrictMono (Y t)) → (∀ t, ‖X t‖ ≤ rough) →
    (∀ t, ‖B₂ t-B₂ ⟨0,left_mem_Icc.2 hT⟩‖ ≤ noise) →
    let error := T*(((2*n+1:ℕ):ℝ)/N)*(outer-(rough+radius))⁻¹
    (∀ t k, |Y t (i k)-X t k| ≤ error) ∧
    ∀ t k, outer-radius-error ≤ |Y t (j k)| := by
  intro i j B₁ B₂ hX hY hSX hSY hPos hNoise error
  let d' := dysonPaddedStart center outer gap d
  let A := dysonPaddedNativeRanks center
  let J := dysonSeparatedBlockNeighbors A
  have hGhostNot (k : Fin n) : j k ∉ A := by
    have hr : j k ∈ range (dysonPaddedGhostRank center) := ⟨k,rfl⟩
    rwa [range_dysonPaddedGhostRank] at hr
  have hGap₀ : 0 ≤ gap := (by positivity : 0 ≤ 2*radius).trans hGap.le
  obtain ⟨F,_,hF⟩ := exists_measurable_dysonPaddedGhostSolution hT hN hRadius hGap hSmall
  let G := F (d' ∘ j,B₂)
  have hG := hF (d' ∘ j,B₂) (fun a b hab => sub_dysonPaddedStart_ge_of_ghosts center
    hGap₀ hWide d ((dysonPaddedGhostRank center).strictMono hab) (hGhostNot a) (hGhostNot b)) hNoise
  have hFpos (t : Icc (0:ℝ) T) : ‖G t-d' ∘ j‖ ≤ radius := (hG.2 t).2.trans hSmall.le
  let Z := dysonPaddedJoinWindow center X G
  have hSZ (t : Icc (0:ℝ) T) : StrictMono (Z t) :=
    strictMono_dysonPaddedJoinWindow_of_ghostBound center hGap₀ hOuter d t
      (hSX t) (hG.2 t).1 (hPos t) (hFpos t)
  have hd : d' ∘ i = d := funext fun k => dysonPaddedStart_native center outer gap d k
  have hX' : AdditiveDriftWindowSolves hT (dysonNativeNormalizedRepulsion N) (d' ∘ i) B₁ X := by
    rwa [hd]
  have hZ : AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N) d' B Z :=
    AdditiveDriftWindowSolves.dysonPadded_join hT center N d' B hX' hG.1 hSX (fun t => (hG.2 t).1) hSZ
  let L := outer-(rough+radius)
  have hL : 0 < L := sub_pos.mpr hOuter
  have hNZ (t : Icc (0:ℝ) T) (k : Fin (2*n+1)) (hk : k ∈ A) : |Z t k| ≤ rough := by
    obtain ⟨a,rfl⟩ := (mem_dysonPaddedNativeRanks center k).1 hk
    change |dysonPaddedJoinWindow center X G t (dysonPaddedRank center a)| ≤ _
    rw [dysonPaddedJoinWindow_native]
    exact (norm_le_pi_norm (X t) a).trans (hPos t)
  have hGZ (t : Icc (0:ℝ) T) (k : Fin (2*n+1)) (hk : k ∉ A) : |Z t k-d' k| ≤ radius := by
    have hr : k ∈ range (dysonPaddedGhostRank center) := by rwa [range_dysonPaddedGhostRank]
    obtain ⟨a,rfl⟩ := hr
    change |dysonPaddedJoinWindow center X G t (dysonPaddedGhostRank center a)-d' (j a)| ≤ _
    rw [dysonPaddedJoinWindow_ghost]
    exact (norm_le_pi_norm (G t-d' ∘ j) a).trans (hFpos t)
  have hCross (t : Icc (0:ℝ) T) (a b : Fin (2*n+1)) (hab : b ∈ Finset.univ \ J a)
      (hne : b ≠ a) : L ≤ |Z t a-Z t b| := by
    have hDiff : ¬(b ∈ A ↔ a ∈ A) := by
      intro h
      apply (Finset.mem_sdiff.1 hab).2
      exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne,Finset.mem_univ _⟩,h⟩
    by_cases ha : a ∈ A
    · have hb : b ∉ A := fun h => hDiff (iff_of_true h ha)
      exact abs_sub_ge_of_dysonPadded_ghost center outer hGap₀ d (Z t) ha hb (hNZ t a ha) (hGZ t b hb)
    · have hb : b ∈ A := by
        by_contra h
        exact hDiff (iff_of_false h ha)
      rw [abs_sub_comm]
      exact abs_sub_ge_of_dysonPadded_ghost center outer hGap₀ d (Z t) hb ha (hNZ t b hb) (hGZ t a ha)
  have hClose := norm_dysonPaddedWindow_sub_block_le hT hN.le hL J hY hZ hSY hSZ hCross
  have hError : ‖Y-Z‖ ≤ error := hClose.trans_eq (by dsimp only [error,L]; ring)
  have hPoint (t : Icc (0:ℝ) T) (k : Fin (2*n+1)) : |Y t k-Z t k| ≤ error :=
    ((norm_le_pi_norm ((Y-Z) t) k).trans (ContinuousMap.norm_coe_le_norm (Y-Z) t)).trans hError
  refine ⟨?_,?_⟩
  · intro t k
    have hp := hPoint t (i k)
    rw [show Z t (i k) = X t k from dysonPaddedJoinWindow_native center X G t k] at hp
    exact hp
  · intro t k
    have hRough : 0 ≤ rough := (norm_nonneg (X t)).trans (hPos t)
    have hOuter₀ : 0 ≤ outer := (add_nonneg hRough hRadius.le).trans hOuter.le
    have hStart : outer ≤ |d' (j k)| := abs_dysonPaddedStart_ghost_ge center hOuter₀ hGap₀ d k
    have hP := hPoint t (j k)
    have hZ := hGZ t (j k) (hGhostNot k)
    have hTriangle : |d' (j k)| ≤ |Y t (j k)|+(radius+error) := by
      have he : d' (j k) = Y t (j k)-((Z t (j k)-d' (j k))+(Y t (j k)-Z t (j k))) := by ring
      nth_rw 1 [he]
      exact (abs_sub _ _).trans (add_le_add_right ((abs_add_le _ _).trans (add_le_add hZ hP)) _)
    linarith only [hStart,hTriangle]


/-- The actual native block stays within the cross-interaction budget
of its padded counterpart, simultaneously at all native ranks and times.
The ghost solution is constructed from the common signal's ghost coordinates. -/
theorem abs_dysonPaddedWindow_sub_native_le {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (center : Fin (n+1)) {N outer gap radius noise rough : ℝ}
    (hN : 0 < N) (hRadius : 0 < radius) (hGap : 2*radius < gap) (hWide : gap ≤ 2*outer)
    (hSmall : noise+T*(((n:ℝ)/N)*(gap-2*radius)⁻¹) < radius) (hOuter : rough+radius < outer)
    (d : Fin (n+1) → ℝ) (B : DysonWindowPath (2*n+1) T)
    {X : DysonWindowPath (n+1) T} {Y : DysonWindowPath (2*n+1) T} :
    let i := dysonPaddedRank center
    let j := dysonPaddedGhostRank center
    let B₁ := shortRangeRankTimeProjection (ContinuousMap.id (Icc (0:ℝ) T)) i B
    let B₂ := shortRangeRankTimeProjection (ContinuousMap.id (Icc (0:ℝ) T)) j B
    AdditiveDriftWindowSolves hT (dysonNativeNormalizedRepulsion N) d B₁ X →
    AdditiveDriftWindowSolves hT (dysonNativeNormalizedRepulsion N) (dysonPaddedStart center outer gap d) B Y →
    (∀ t, StrictMono (X t)) → (∀ t, StrictMono (Y t)) → (∀ t, ‖X t‖ ≤ rough) →
    (∀ t, ‖B₂ t-B₂ ⟨0,left_mem_Icc.2 hT⟩‖ ≤ noise) →
    ∀ t k, |Y t (i k)-X t k| ≤ T*(((2*n+1:ℕ):ℝ)/N)*(outer-(rough+radius))⁻¹ := by
  intro i j B₁ B₂ hX hY hSX hSY hPos hNoise
  exact (dysonPaddedWindow_native_and_ghost_bounds hT center hN hRadius hGap hWide hSmall hOuter d B
    hX hY hSX hSY hPos hNoise).1

end LevyProbe
