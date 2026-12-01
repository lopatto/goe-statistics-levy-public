module

public import Gaussian.DysonWindowClosedExit
public import Gaussian.DysonUniformGaps

/-! Closed adjacent-gap exits at the exact reciprocal-cap boundary. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Topology

namespace LevyProbe

/-- The closed set where at least one adjacent gap is at or below the cap threshold. -/
def dysonAdjacentGapBadSet (n : ℕ) (γ : ℝ) : Set (Fin (n+1) → ℝ) :=
  {x | ∃ i, dysonAdjacentGap x i ≤ γ}

theorem isClosed_dysonAdjacentGapBadSet (n : ℕ) (γ : ℝ) :
    IsClosed (dysonAdjacentGapBadSet n γ) := by
  have h : dysonAdjacentGapBadSet n γ = ⋃ i : Fin n, {x | dysonAdjacentGap x i ≤ γ} := by
    ext x
    simp [dysonAdjacentGapBadSet]
  rw [h]
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_le ((continuous_apply i.succ).sub (continuous_apply i.castSucc)) continuous_const

theorem monotone_dysonAdjacentGapBadSet (n : ℕ) : Monotone (dysonAdjacentGapBadSet n) := by
  intro γ δ h x hx
  obtain ⟨i,hi⟩ := hx
  exact ⟨i,hi.trans h⟩

/-- All pairwise gaps meet the reciprocal cap whenever all adjacent gaps are above the
threshold. This lets one use nested cap compatibility for any fixed interaction mask. -/
theorem dysonAdjacentGap_abs_pair_of_not_mem_badSet {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {x : Fin (n+1) → ℝ} (hx : x ∉ dysonAdjacentGapBadSet n γ)
    {i j : Fin (n+1)} (hij : i ≠ j) :
    γ ≤ |x i-x j| :=
  dysonAdjacentGap_le_abs_pair hγ (fun k => (lt_of_not_ge (fun h => hx ⟨k,h⟩)).le) hij

/-- Starting above a positive cap, all adjacent gaps stay at least the cap threshold up to
and including the first closed exit. -/
theorem dysonAdjacentGap_le_at_closed_exit {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (γ : ℝ)
    (X : DysonWindowPath (n+1) T)
    (h₀ : X ⟨0,left_mem_Icc.2 hT⟩ ∉ dysonAdjacentGapBadSet n γ)
    {t : ℝ} (ht : t ∈ Icc 0 (dysonWindowFirstHit hT (dysonAdjacentGapBadSet n γ) X)) (i : Fin n) :
    γ ≤ dysonAdjacentGap (extendDysonWindowPath hT X t) i := by
  let A := dysonAdjacentGapBadSet n γ
  let τ := dysonWindowFirstHit hT A X
  let f (v : ℝ) := dysonAdjacentGap (extendDysonWindowPath hT X v) i
  have hA := isClosed_dysonAdjacentGapBadSet n γ
  have hτ := dysonWindowFirstHit_mem_Icc hT hA X
  have hT₀ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
  have hStart : γ ≤ f 0 := by
    have h := lt_of_not_ge (fun hh : dysonAdjacentGap (X ⟨0,hT₀⟩) i ≤ γ => h₀ ⟨i,hh⟩)
    unfold f
    rw [extendDysonWindowPath_of_mem hT _ hT₀]
    exact h.le
  have hBefore : Ico 0 τ ⊆ {v | γ ≤ f v} := by
    intro v hv
    have h := dysonWindowFirstHit_state_not_mem_before hT hA X hv.1 hv.2
    exact (lt_of_not_ge fun hh => h ⟨i,hh⟩).le
  have hC : Continuous f :=
    (((continuous_apply i.succ).comp (continuous_extendDysonWindowPath hT X)).sub
      ((continuous_apply i.castSucc).comp (continuous_extendDysonWindowPath hT X)))
  rcases eq_or_lt_of_le hτ.1 with e | h
  · have he : t = 0 := le_antisymm (ht.2.trans_eq e.symm) ht.1
    rw [he]
    exact hStart
  · have hClosure := closure_minimal hBefore (isClosed_le continuous_const hC)
    rw [closure_Ico h.ne] at hClosure
    exact hClosure ht

/-- If exit occurs before the terminal sentinel, some adjacent gap equals the cap threshold. -/
theorem exists_eq_dysonAdjacentGap_at_closed_exit {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (γ : ℝ)
    (X : DysonWindowPath (n+1) T)
    (h₀ : X ⟨0,left_mem_Icc.2 hT⟩ ∉ dysonAdjacentGapBadSet n γ)
    (h : dysonWindowFirstHit hT (dysonAdjacentGapBadSet n γ) X < T) :
    ∃ i : Fin n, dysonAdjacentGap (extendDysonWindowPath hT X
      (dysonWindowFirstHit hT (dysonAdjacentGapBadSet n γ) X)) i = γ := by
  have hA := isClosed_dysonAdjacentGapBadSet n γ
  obtain ⟨i,hi⟩ := dysonWindowFirstHit_state_mem_of_lt hT hA X h
  have ht := dysonWindowFirstHit_mem_Icc hT hA X
  exact ⟨i,le_antisymm hi (dysonAdjacentGap_le_at_closed_exit hT γ X h₀ ⟨ht.1,le_rfl⟩ i)⟩

end LevyProbe
