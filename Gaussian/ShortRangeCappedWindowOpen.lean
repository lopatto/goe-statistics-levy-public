module

public import Gaussian.ShortRangeCappedWindowFamily

/-! On a strict safe window the uncapped solution locally equals one continuous capped map. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace LevyProbe

/-- A globally chosen solution of the capped equation is a continuous map of its input. -/
theorem continuous_shortRangeCappedWindowMap {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (J : Fin n → Finset (Fin n)) {N γ : ℝ} (hN : 0 < N) (hγ : 0 < γ)
    {F : (Fin n → ℝ) × DysonWindowPath n T → DysonWindowPath n T}
    (hF : ∀ p, AdditiveDriftWindowSolves hT (shortRangeCappedRepulsion J N γ) p.1 p.2 (F p)) :
    Continuous F := by
  have hLip := lipschitzWith_shortRangeCappedRepulsion J hN hγ
  have hNorm : ∀ x, ‖shortRangeCappedRepulsion J N γ x‖ ≤
      (⟨N⁻¹*((Fintype.card (Fin n):ℝ)*γ⁻¹),by positivity⟩ : ℝ≥0) :=
    norm_shortRangeCappedRepulsion_le J hN hγ
  obtain ⟨G,hG,hSol⟩ := exists_lipschitz_additiveDriftWindowSolutionMap hT hLip hNorm
  have hEq : F = G := funext fun p => (hF p).eq_of_same_input hLip (hSol p)
  rw [hEq]
  exact hG.continuous

/-- The strict safe configurations of one continuous capped map give an open set of inputs.
On that set the selected uncapped map agrees with the same capped map. -/
theorem exists_open_shortRangeCappedWindow_safe {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (J : Fin (n+1) → Finset (Fin (n+1))) {N γ : ℝ} (hN : 0 < N) (hγ : 0 < γ)
    {F X : (Fin (n+1) → ℝ) × DysonWindowPath (n+1) T → DysonWindowPath (n+1) T}
    (hF : ∀ p, AdditiveDriftWindowSolves hT (shortRangeCappedRepulsion J N γ) p.1 p.2 (F p))
    (hX : ∀ p, dysonWindowFirstHit hT (dysonAdjacentGapBadSet n γ) (F p) = T →
      X p = F p ∧ AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N) p.1 p.2 (X p)) :
    ∃ S : Set ((Fin (n+1) → ℝ) × DysonWindowPath (n+1) T), IsOpen S ∧
      (∀ p, p ∈ S ↔ ∀ t, F p t ∉ dysonAdjacentGapBadSet n γ) ∧
      ∀ p ∈ S, X p = F p ∧
        AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N) p.1 p.2 (X p) ∧
        ∀ t, StrictMono (X p t) := by
  let A := dysonAdjacentGapBadSet n γ
  let W : Set (DysonWindowPath (n+1) T) := {f | MapsTo f univ Aᶜ}
  have hA : IsClosed A := isClosed_dysonAdjacentGapBadSet n γ
  have hW : IsOpen W := ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hA.isOpen_compl
  have hFC := continuous_shortRangeCappedWindowMap hT J hN hγ hF
  let S := F ⁻¹' W
  have hS (p) : p ∈ S ↔ ∀ t, F p t ∉ A := by
    simp only [S,W,Set.mem_preimage,Set.mem_ofPred_eq,Set.mapsTo_univ_iff,Set.mem_compl_iff]
  refine ⟨S,hW.preimage hFC,hS,?_⟩
  intro p hp
  have hp' := (hS p).1 hp
  have hh := dysonWindowFirstHit_mem_Icc hT hA (F p)
  have hEnd : dysonWindowFirstHit hT A (F p) = T := by
    apply le_antisymm hh.2
    by_contra! hlt
    have hHit := dysonWindowFirstHit_state_mem_of_lt hT hA (F p) hlt
    rw [extendDysonWindowPath_of_mem hT _ hh] at hHit
    exact hp' _ hHit
  obtain ⟨hEq,hSol⟩ := hX p hEnd
  refine ⟨hEq,hSol,?_⟩
  intro t
  rw [hEq]
  apply Fin.strictMono_iff_lt_succ.2
  intro i
  apply sub_pos.1
  have h : γ < dysonAdjacentGap (F p t) i := lt_of_not_ge fun hh => hp' t ⟨i,hh⟩
  exact hγ.trans h

/-- If a cap survives a positive horizon, every strictly finer cap is strictly safe along
its entire trajectory, including the terminal time. -/
theorem shortRangeCappedWindow_strict_safe_of_survival {n : ℕ} {T : ℝ} (hT : 0 < T)
    {γ γ' : ℝ} (hγ : γ' < γ)
    {X Y : DysonWindowPath (n+1) T}
    (hSame : EqOn (extendDysonWindowPath hT.le X) (extendDysonWindowPath hT.le Y) (Icc 0 T))
    (hEnd : dysonWindowFirstHit hT.le (dysonAdjacentGapBadSet n γ) X = T) :
    ∀ t, Y t ∉ dysonAdjacentGapBadSet n γ' := by
  have hA := isClosed_dysonAdjacentGapBadSet n γ
  have h0 : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hStart : X ⟨0,h0⟩ ∉ dysonAdjacentGapBadSet n γ := by
    have h := dysonWindowFirstHit_state_not_mem_before hT.le hA X (u:=0) le_rfl (hEnd.symm ▸ hT)
    rwa [extendDysonWindowPath_of_mem hT.le X h0] at h
  intro t h
  obtain ⟨i,hi⟩ := h
  have ht : t.val ∈ Icc 0 (dysonWindowFirstHit hT.le (dysonAdjacentGapBadSet n γ) X) := hEnd.symm ▸ t.property
  have hg := dysonAdjacentGap_le_at_closed_exit hT.le γ X hStart ht i
  rw [hSame t.property,extendDysonWindowPath_of_mem hT.le Y t.property] at hg
  exact hγ.not_ge (hg.trans hi)

/-- At every survivor of a positive horizon, the uncapped map locally agrees with a single
finer capped map. In particular the selected uncapped path is continuous in all inputs there. -/
theorem continuousAt_shortRangeCappedWindow_uncapped_of_survival {n : ℕ} {T : ℝ} (hT : 0 < T)
    (J : Fin (n+1) → Finset (Fin (n+1))) {N : ℝ} (hN : 0 < N)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (hγM : StrictAnti γ)
    {X : (Fin (n+1) → ℝ) × DysonWindowPath (n+1) T → DysonWindowPath (n+1) T}
    {F : ℕ → (Fin (n+1) → ℝ) × DysonWindowPath (n+1) T → DysonWindowPath (n+1) T}
    (hCap : ∀ k p, AdditiveDriftWindowSolves hT.le (shortRangeCappedRepulsion J N (γ k))
      p.1 p.2 (F k p))
    (hSame : ∀ p {k l}, k ≤ l →
      EqOn (extendDysonWindowPath hT.le (F k p)) (extendDysonWindowPath hT.le (F l p))
        (Icc 0 (dysonWindowFirstHit hT.le (dysonAdjacentGapBadSet n (γ k)) (F k p))))
    (hUncap : ∀ p k, dysonWindowFirstHit hT.le (dysonAdjacentGapBadSet n (γ k)) (F k p) = T →
      X p = F k p ∧ AdditiveDriftWindowSolves hT.le (shortRangeMaskedDysonRepulsion J N) p.1 p.2 (X p))
    {p : (Fin (n+1) → ℝ) × DysonWindowPath (n+1) T}
    (hP : ∃ k, dysonWindowFirstHit hT.le (dysonAdjacentGapBadSet n (γ k)) (F k p) = T) :
    ContinuousAt X p := by
  obtain ⟨k,hk⟩ := hP
  let l := k+1
  have hkl : k ≤ l := Nat.le_succ k
  have hF := hSame p hkl
  rw [hk] at hF
  have hFine := shortRangeCappedWindow_strict_safe_of_survival hT (hγM (Nat.lt_succ_self k)) hF hk
  obtain ⟨S,hS,hSiff,hX⟩ := exists_open_shortRangeCappedWindow_safe hT.le J hN (hγ l)
    (hCap l) (fun p => hUncap p l)
  have hP' : p ∈ S := (hSiff p).2 hFine
  have hNhd : ∀ᶠ q in 𝓝 p, q ∈ S := hS.mem_nhds hP'
  have hEq : F l =ᶠ[𝓝 p] X := hNhd.mono fun q hq => (hX q hq).1.symm
  exact (continuous_shortRangeCappedWindowMap hT.le J hN (hγ l) (hCap l)).continuousAt.congr hEq

end LevyProbe
