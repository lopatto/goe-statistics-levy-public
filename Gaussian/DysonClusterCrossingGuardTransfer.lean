module

public import Gaussian.DysonClusterCappedGuard

/-! An actual pre-exit crossing satisfies its cap's closed gap guard. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- For a crossing below a radius strictly smaller than the starting radius, all cap-independent
configuration conditions up to the first hit imply the corresponding closed capped guard. -/
theorem shortRange_cluster_crossing_closed_guard {Ω : Type*} {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Finset (Fin (n+1))) {γ ξ K U ℓ d : ℝ} (hℓd : ℓ < d)
    (X : Ω → DysonWindowPath (n+1) T) {w : Ω} {u : ℝ} (hu : u ∈ Icc 0 T)
    (hInit : d ≤ dysonClusterRadiusSq (fun i : A => X w ⟨0,left_mem_Icc.2 hT⟩ i.val))
    (hLow : dysonClusterRadiusSq (fun i : A => extendDysonWindowPath hT (X w) u i.val) < ℓ)
    (hSafe : ∀ s ∈ Icc (0:ℝ) u, s ≤ dysonWindowFirstHit hT (dysonAdjacentGapBadSet n γ) (X w) ∧
      extendDysonWindowPath hT (X w) s ∈ dysonClusterCappedConfig A 0 ξ K U) :
    ∀ s ∈ Icc (0:ℝ) u, w ∈ dysonClusterCappedGuard hT A γ ξ K U X s := by
  have hu₀ : 0 < u := by
    refine lt_of_le_of_ne hu.1 ?_
    intro he
    rw [← he,extendDysonWindowPath_of_mem hT _ (left_mem_Icc.2 hT)] at hLow
    exact hℓd.not_ge (hInit.trans hLow.le)
  have hA := isClosed_dysonAdjacentGapBadSet n γ
  have hExit := hu₀.trans_le (hSafe u ⟨hu.1,le_rfl⟩).1
  have hStart := dysonWindowFirstHit_state_not_mem_before hT hA (X w) le_rfl hExit
  rw [extendDysonWindowPath_of_mem hT _ (left_mem_Icc.2 hT)] at hStart
  intro s hs
  obtain ⟨hTime,hConfig⟩ := hSafe s hs
  refine ⟨hTime,?_⟩
  exact ⟨fun i => dysonAdjacentGap_le_at_closed_exit hT γ (X w) hStart ⟨hs.1,hTime⟩ i,hConfig.2⟩

end LevyProbe
