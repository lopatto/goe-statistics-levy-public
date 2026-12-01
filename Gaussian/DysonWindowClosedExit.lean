module

public import Gaussian.DysonSolutionPrefix
import Mathlib.Topology.Order.Compact

/-! Closed-set exit times on compact windows and their causal stopped paths. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Topology

namespace LevyProbe

/-- The first time the path enters a closed bad set, capped at the terminal time.
The terminal time is a sentinel even if the path never reaches the bad set. -/
def dysonWindowFirstHit {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (A : Set (Fin n → ℝ))
    (X : DysonWindowPath n T) : ℝ :=
  sInf (insert T {u ∈ Icc (0:ℝ) T | extendDysonWindowPath hT X u ∈ A})

private theorem isLeast_dysonWindowFirstHit {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {A : Set (Fin n → ℝ)} (hA : IsClosed A) (X : DysonWindowPath n T) :
    IsLeast (insert T {u ∈ Icc (0:ℝ) T | extendDysonWindowPath hT X u ∈ A})
      (dysonWindowFirstHit hT A X) := by
  have hSet : {u ∈ Icc (0:ℝ) T | extendDysonWindowPath hT X u ∈ A} =
      Icc 0 T ∩ (extendDysonWindowPath hT X) ⁻¹' A := rfl
  have hK : IsCompact (insert T (Icc 0 T ∩ (extendDysonWindowPath hT X) ⁻¹' A)) :=
    (isCompact_Icc.inter_right (hA.preimage (continuous_extendDysonWindowPath hT X))).insert T
  unfold dysonWindowFirstHit
  rw [hSet]
  exact hK.isLeast_sInf (insert_nonempty _ _)

theorem dysonWindowFirstHit_mem_Icc {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {A : Set (Fin n → ℝ)} (hA : IsClosed A) (X : DysonWindowPath n T) :
    dysonWindowFirstHit hT A X ∈ Icc 0 T := by
  rcases mem_insert_iff.1 (isLeast_dysonWindowFirstHit hT hA X).1 with e | h
  · rw [e]
    exact right_mem_Icc.2 hT
  · exact h.1

theorem dysonWindowFirstHit_state_mem_of_lt {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {A : Set (Fin n → ℝ)} (hA : IsClosed A) (X : DysonWindowPath n T)
    (ht : dysonWindowFirstHit hT A X < T) :
    extendDysonWindowPath hT X (dysonWindowFirstHit hT A X) ∈ A :=
  ((mem_insert_iff.1 (isLeast_dysonWindowFirstHit hT hA X).1).resolve_left ht.ne).2

theorem dysonWindowFirstHit_le_of_state_mem {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {A : Set (Fin n → ℝ)} (hA : IsClosed A) (X : DysonWindowPath n T)
    {u : ℝ} (hu : u ∈ Icc 0 T) (h : extendDysonWindowPath hT X u ∈ A) :
    dysonWindowFirstHit hT A X ≤ u :=
  (isLeast_dysonWindowFirstHit hT hA X).2 (mem_insert_of_mem _ ⟨hu,h⟩)

theorem dysonWindowFirstHit_state_not_mem_before {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {A : Set (Fin n → ℝ)} (hA : IsClosed A) (X : DysonWindowPath n T)
    {u : ℝ} (hu : 0 ≤ u) (hlt : u < dysonWindowFirstHit hT A X) :
    extendDysonWindowPath hT X u ∉ A := fun h =>
  hlt.not_ge (dysonWindowFirstHit_le_of_state_mem hT hA X
    ⟨hu,hlt.le.trans (dysonWindowFirstHit_mem_Icc hT hA X).2⟩ h)

/-- The sublevel event before the sentinel is exactly an observed hit on the shorter window. -/
theorem dysonWindowFirstHit_le_iff {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {A : Set (Fin n → ℝ)} (hA : IsClosed A) (X : DysonWindowPath n T)
    {u : ℝ} (hu : u < T) :
    dysonWindowFirstHit hT A X ≤ u ↔
      ∃ v ∈ Icc 0 u, extendDysonWindowPath hT X v ∈ A := by
  constructor
  · intro h
    exact ⟨_,⟨(dysonWindowFirstHit_mem_Icc hT hA X).1,h⟩,
      dysonWindowFirstHit_state_mem_of_lt hT hA X (h.trans_lt hu)⟩
  · rintro ⟨v,hv,h⟩
    exact (dysonWindowFirstHit_le_of_state_mem hT hA X ⟨hv.1,hv.2.trans hu.le⟩ h).trans hv.2

/-- The first-hit time of a closed set is Borel as a function of a continuous path. -/
theorem measurable_dysonWindowFirstHit {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {A : Set (Fin n → ℝ)} (hA : IsClosed A) :
    Measurable (dysonWindowFirstHit hT A) := by
  apply measurable_of_Iic
  intro u
  by_cases hu : u < T
  · let Z := (Subtype.val : Icc (0:ℝ) T → ℝ) ⁻¹' Iic u
    have hZ : IsCompact Z := (isClosed_Iic.preimage continuous_subtype_val).isCompact
    have hOpen := ContinuousMap.isOpen_setOfPred_mapsTo hZ hA.isOpen_compl
    have hEq : (dysonWindowFirstHit hT A) ⁻¹' Iic u = {X : DysonWindowPath n T | MapsTo X Z Aᶜ}ᶜ := by
      ext X
      change dysonWindowFirstHit hT A X ≤ u ↔ ¬ MapsTo X Z Aᶜ
      rw [dysonWindowFirstHit_le_iff hT hA X hu]
      constructor
      · rintro ⟨v,hv,hA_v⟩ hMap
        have hvT : v ∈ Icc 0 T := ⟨hv.1,hv.2.trans hu.le⟩
        have hBad := hMap (show (⟨v,hvT⟩ : Icc (0:ℝ) T) ∈ Z from hv.2)
        rw [extendDysonWindowPath_of_mem hT X hvT] at hA_v
        exact hBad hA_v
      · intro h
        by_contra! hNo
        apply h
        intro t ht
        have hNo' := hNo t.val ⟨t.property.1,ht⟩
        rw [extendDysonWindowPath_of_mem hT X t.property] at hNo'
        exact hNo'
    rw [hEq]
    exact hOpen.measurableSet.compl
  · have h : (dysonWindowFirstHit hT A) ⁻¹' Iic u = univ := by
      ext X
      simp only [mem_preimage,mem_Iic,mem_univ,iff_true]
      exact (dysonWindowFirstHit_mem_Icc hT hA X).2.trans (le_of_not_gt hu)
    rw [h]
    exact MeasurableSet.univ

/-- The first-hit time restricted to a prefix is the original first-hit time capped
by the end of the prefix. -/
theorem dysonWindowFirstHit_restrict {n : ℕ} {U T : ℝ} (hU : 0 ≤ U) (hUT : U ≤ T)
    {A : Set (Fin n → ℝ)} (hA : IsClosed A) (X : DysonWindowPath n T) :
    dysonWindowFirstHit hU A (restrictDysonWindowPath hUT X) =
      min U (dysonWindowFirstHit (hU.trans hUT) A X) := by
  let hT := hU.trans hUT
  let Y := restrictDysonWindowPath hUT X
  let a := dysonWindowFirstHit hT A X
  let b := dysonWindowFirstHit hU A Y
  have ha : a ∈ Icc 0 T := dysonWindowFirstHit_mem_Icc hT hA X
  have hb : b ∈ Icc 0 U := dysonWindowFirstHit_mem_Icc hU hA Y
  have hXY (t : ℝ) (ht : t ∈ Icc 0 U) :
      extendDysonWindowPath hU Y t = extendDysonWindowPath hT X t := by
    rw [extendDysonWindowPath_of_mem hU Y ht,extendDysonWindowPath_of_mem hT X (Icc_subset_Icc_right hUT ht)]
    rfl
  change b = min U a
  refine le_antisymm (le_min hb.2 ?_) ?_
  · by_cases h : a < U
    · have hHit : extendDysonWindowPath hT X a ∈ A :=
        dysonWindowFirstHit_state_mem_of_lt hT hA X (h.trans_le hUT)
      have haU : a ∈ Icc 0 U := ⟨ha.1,h.le⟩
      exact dysonWindowFirstHit_le_of_state_mem hU hA Y haU ((hXY a haU).symm ▸ hHit)
    · exact hb.2.trans (le_of_not_gt h)
  · by_cases h : b < U
    · have hHit : extendDysonWindowPath hU Y b ∈ A := dysonWindowFirstHit_state_mem_of_lt hU hA Y h
      exact (min_le_right U a).trans (dysonWindowFirstHit_le_of_state_mem hT hA X
        (Icc_subset_Icc_right hUT hb) ((hXY b hb) ▸ hHit))
    · exact (min_le_left U a).trans (le_of_not_gt h)

end LevyProbe
