module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-! Equal-position groups in a finite ordered limit and separation from other groups. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- A weakly increasing vector with a repeated value has a repeated adjacent pair. -/
theorem exists_eq_adjacent_of_monotone_not_strictMono {n : ℕ} {L : Fin (n+1) → ℝ}
    (hL : Monotone L) (h : ¬StrictMono L) : ∃ i : Fin n, L i.castSucc = L i.succ := by
  have he : ∃ i : Fin n, ¬L i.castSucc < L i.succ := by
    simpa only [Fin.strictMono_iff_lt_succ,not_forall] using h
  obtain ⟨i,hi⟩ := he
  exact ⟨i,le_antisymm (hL (show i.castSucc ≤ i.succ from Fin.castSucc_lt_succ.le)) (le_of_not_gt hi)⟩

/-- The finite-order limit preserves all weak inequalities of the ordered paths. -/
theorem monotone_of_tendsto_ordered_vector {α ι : Type*} [LinearOrder ι]
    {l : Filter α} [l.NeBot] {X : α → ι → ℝ} {L : ι → ℝ}
    (hX : Tendsto X l (𝓝 L)) (hMono : ∀ᶠ t in l, Monotone (X t)) : Monotone L := by
  intro i j hij
  exact le_of_tendsto_of_tendsto ((tendsto_pi_nhds.mp hX) i) ((tendsto_pi_nhds.mp hX) j)
    (hMono.mono fun _ ht => ht hij)

/-- Near the limiting time, any selected equal-position group is separated
simultaneously from every distinct group by one positive gap. -/
theorem exists_eventually_collisionCluster_separation {α ι : Type*}
    [Fintype ι] [Nonempty ι] {l : Filter α} {X : α → ι → ℝ} {L : ι → ℝ}
    (hX : Tendsto X l (𝓝 L)) (c : ℝ) :
    ∃ δ > 0, ∀ᶠ t in l, ∀ i j, L i = c → L j ≠ c → δ < |X t i-X t j| := by
  classical
  let g (p : ι × ι) := if L p.1 = c ∧ L p.2 ≠ c then |L p.1-L p.2|/2 else 1
  have hg (p : ι × ι) : 0 < g p := by
    unfold g
    by_cases h : L p.1 = c ∧ L p.2 ≠ c
    · rw [ite_eq_left h]
      exact half_pos (abs_pos.mpr (sub_ne_zero.mpr (h.1.symm ▸ h.2.symm)))
    · rw [ite_eq_right h]
      exact zero_lt_one
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  refine ⟨g p,hg p,(eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)⟩
  by_cases h : L i = c ∧ L j ≠ c
  · have hGap : g p < |L i-L j| := by
      have hLe := hp (i,j) (Finset.mem_univ _)
      change g p ≤ g (i,j) at hLe
      unfold g at hLe
      rw [ite_eq_left h] at hLe
      linarith only [hLe,hg p]
    have ht := ((tendsto_pi_nhds.mp hX i).sub (tendsto_pi_nhds.mp hX j)).abs
    exact ((tendsto_order.mp ht).1 _ hGap).mono fun _ ht _ _ => ht
  · exact Eventually.of_forall fun _ hi hj => (h ⟨hi,hj⟩).elim

end LevyProbe
