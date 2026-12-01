module

public import Gaussian.ShortRangeCappedWindowFamily
public import Gaussian.ShortRangeParticleKernelMap
public import Gaussian.AdditiveDriftWindowCompatibility

/-! Any strictly ordered compact shortened path agrees with the common capped selector. -/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace LevyProbe

/-- A strictly ordered compact solution has
one cap below every adjacent gap. That cap has no exit before the horizon,
and its solution coincides with the given path by Lipschitz uniqueness. -/
theorem exists_surviving_shortRangeCap_of_strictSolution
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (J : Fin (n+1) → Finset (Fin (n+1)))
    {N : ℝ} (hN : 0 < N) {γ : ℕ → ℝ}
    (hγ : ∀ k, 0 < γ k) (hLim : Tendsto γ atTop (𝓝 0))
    {z : Fin (n+1) → ℝ} {B X : DysonWindowPath (n+1) T} {Cap : ℕ → DysonWindowPath (n+1) T}
    (hX : AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N) z B X)
    (hOrdered : ∀ t, StrictMono (X t))
    (hCap : ∀ k, AdditiveDriftWindowSolves hT (shortRangeCappedRepulsion J N (γ k)) z B (Cap k)) :
    ∃ k, Cap k = X ∧ dysonWindowFirstHit hT (dysonAdjacentGapBadSet n (γ k)) (Cap k) = T := by
  obtain ⟨g,hg,hGap⟩ := exists_pos_shortRangeUniformGap X
    (fun t => (hOrdered t).injective)
  obtain ⟨k,hk⟩ := (hLim.eventually_lt_const hg).exists
  have hSafe (t : Icc (0:ℝ) T) : X t ∉ dysonAdjacentGapBadSet n (γ k) := by
    rintro ⟨i,hi⟩
    have hlt := (hOrdered t) (Fin.castSucc_lt_succ (i:=i))
    have hD := hGap t i.succ i.castSucc (ne_of_gt (Fin.castSucc_lt_succ (i:=i)))
    rw [abs_of_pos (sub_pos.mpr hlt)] at hD
    exact hk.not_ge (hD.trans hi)
  have hCapped : AdditiveDriftWindowSolves hT (shortRangeCappedRepulsion J N (γ k)) z B X :=
    hX.congr_drift (fun t => (shortRangeCappedRepulsion_eq_masked_of_safe J N (hγ k) (hSafe t)).symm)
  have hEq := (hCap k).eq_of_same_input
    (lipschitzWith_shortRangeCappedRepulsion J hN (hγ k)) hCapped
  let A := dysonAdjacentGapBadSet n (γ k)
  let τ := dysonWindowFirstHit hT A (Cap k)
  have hτ := dysonWindowFirstHit_mem_Icc hT (isClosed_dysonAdjacentGapBadSet n (γ k)) (Cap k)
  refine ⟨k,hEq,le_antisymm hτ.2 ?_⟩
  by_contra! hlt
  have hHit := dysonWindowFirstHit_state_mem_of_lt hT (isClosed_dysonAdjacentGapBadSet n (γ k)) (Cap k) hlt
  let t : Icc (0:ℝ) T := ⟨τ,hτ⟩
  have he : extendDysonWindowPath hT (Cap k) τ = X t :=
    (extendDysonWindowPath_of_mem hT (Cap k) hτ).trans
      (congrArg (fun Y : DysonWindowPath (n+1) T => Y t) hEq)
  exact hSafe t (he ▸ hHit)

end LevyProbe
