module

public import Gaussian.DysonWindowGapExit
import Mathlib.Order.Filter.Finite

/-! The actual gap caps start safely at all sufficiently small thresholds. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- A continuous path which starts outside the closed bad set has positive
first-hit time in any strictly positive horizon. -/
theorem dysonWindowFirstHit_pos_of_initial_not_mem {n : ℕ} {T : ℝ} (hT : 0 < T)
    {A : Set (Fin n → ℝ)} (hA : IsClosed A) (X : DysonWindowPath n T)
    (h₀ : X ⟨0,left_mem_Icc.mpr hT.le⟩ ∉ A) : 0 < dysonWindowFirstHit hT.le A X := by
  have h := dysonWindowFirstHit_mem_Icc hT.le hA X
  by_contra! hn
  have hEq := le_antisymm hn h.1
  have hLt : dysonWindowFirstHit hT.le A X < T := hEq.trans_lt hT
  have hHit := dysonWindowFirstHit_state_mem_of_lt hT.le hA X hLt
  rw [hEq,extendDysonWindowPath_of_mem hT.le X (left_mem_Icc.mpr hT.le)] at hHit
  exact h₀ hHit

/-- With one common simple start and caps tending to zero, a family which
never reaches its full horizon has positive limiting lifetime and eventually
realizes an exact adjacent gap threshold at every cap boundary. -/
theorem shortRange_gapCaps_geometry_of_no_survivor {n : ℕ} {T : ℝ} (hT : 0 < T)
    (γ : ℕ → ℝ) (hγ : ∀ k, 0 < γ k) (hLim : Tendsto γ atTop (𝓝 0))
    (x : ℕ → DysonWindowPath (n+1) T) (x₀ : Fin (n+1) → ℝ) (h₀ : StrictMono x₀)
    (hStart : ∀ k, x k ⟨0,left_mem_Icc.mpr hT.le⟩ = x₀) :
    let τ (k : ℕ) := dysonWindowFirstHit hT.le (dysonAdjacentGapBadSet n (γ k)) (x k)
    (∀ k, τ k < T) →
    BddAbove (range τ) ∧ 0 < sSup (range τ) ∧
    (∀ k t, t ∈ Ico 0 (τ k) → StrictMono (extendDysonWindowPath hT.le (x k) t)) ∧
    ∀ᶠ k in atTop, ∃ i : Fin n,
      dysonAdjacentGap (extendDysonWindowPath hT.le (x k) (τ k)) i = γ k := by
  intro τ hNo
  have hSafe : ∀ᶠ k in atTop, x k ⟨0,left_mem_Icc.mpr hT.le⟩ ∉ dysonAdjacentGapBadSet n (γ k) := by
    have hGap (i : Fin n) : 0 < dysonAdjacentGap x₀ i :=
      sub_pos.mpr (Fin.strictMono_iff_lt_succ.mp h₀ i)
    have hEvery : ∀ᶠ k in atTop, ∀ i : Fin n, γ k < dysonAdjacentGap x₀ i :=
      eventually_all.mpr fun i => (tendsto_order.mp hLim).2 _ (hGap i)
    filter_upwards [hEvery] with k hk
    rw [hStart k]
    rintro ⟨i,hi⟩
    exact (hk i).not_ge hi
  have hB : BddAbove (range τ) := ⟨T,by rintro _ ⟨k,rfl⟩; exact (hNo k).le⟩
  refine ⟨hB,?_,?_,?_⟩
  · obtain ⟨k,hk⟩ := hSafe.exists
    exact (dysonWindowFirstHit_pos_of_initial_not_mem hT
      (isClosed_dysonAdjacentGapBadSet n (γ k)) (x k) hk).trans_le (le_ciSup hB k)
  · intro k t ht
    have hn := dysonWindowFirstHit_state_not_mem_before hT.le
      (isClosed_dysonAdjacentGapBadSet n (γ k)) (x k) ht.1 ht.2
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hd : γ k < dysonAdjacentGap (extendDysonWindowPath hT.le (x k) t) i :=
      lt_of_not_ge (fun hi => hn ⟨i,hi⟩)
    exact sub_pos.mp ((hγ k).trans hd)
  · filter_upwards [hSafe] with k hk
    exact exists_eq_dysonAdjacentGap_at_closed_exit hT.le (γ k) (x k) hk (hNo k)

end LevyProbe
