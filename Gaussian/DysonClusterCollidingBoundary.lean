module

public import Gaussian.DysonClusterCapBoundaries
public import Gaussian.DysonCollisionClusters
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-! Vanishing caps force an adjacent collision in the finite common left limit. -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace LevyProbe

/-- If a boundary vector realizes a vanishing adjacent gap at every large
cap, its limit has a repeated adjacent value. The index may vary with the cap. -/
theorem exists_eq_adjacent_of_tendsto_cap_gaps {n : ℕ}
    {X : ℕ → Fin (n+1) → ℝ} {L : Fin (n+1) → ℝ} {γ : ℕ → ℝ}
    (hL : Tendsto X atTop (𝓝 L)) (hOrder : Monotone L) (hγ : Tendsto γ atTop (𝓝 0))
    (hCap : ∀ᶠ k in atTop, ∃ i : Fin n, X k i.succ-X k i.castSucc = γ k) :
    ∃ i : Fin n, L i.castSucc = L i.succ := by
  apply exists_eq_adjacent_of_monotone_not_strictMono hOrder
  intro hStrict
  have hEvery : ∀ᶠ k in atTop, ∀ i : Fin n, γ k < X k i.succ-X k i.castSucc :=
    eventually_all.mpr fun i => by
      have hd : 0 < L i.succ-L i.castSucc := sub_pos.mpr (Fin.strictMono_iff_lt_succ.mp hStrict i)
      have hT := ((tendsto_pi_nhds.mp hL) i.succ).sub ((tendsto_pi_nhds.mp hL) i.castSucc)
      have hγ' := (tendsto_order.mp hγ).2 _ (half_pos hd)
      have hT' := (tendsto_order.mp hT).1 _ (half_lt_self hd)
      filter_upwards [hγ',hT'] with k h₁ h₂
      exact h₁.trans h₂
  obtain ⟨k,hk,hk'⟩ := (hEvery.and hCap).exists
  obtain ⟨i,hi⟩ := hk'
  have h := hk i
  rw [hi] at h
  exact (lt_irrefl _ h)

end LevyProbe
