module

public import Gaussian.ShortRangeCompensatedLimit
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-! Boundary values of consistent finite caps converge to the left limit of their common path. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- A cap can end at the limiting time itself. Continuity up to each
individual end still identifies all cap-boundary values in the limit. -/
theorem tendsto_shortRange_cap_boundary_values {ι : Type*} [Fintype ι]
    {X : ℝ → ι → ℝ} {L : ι → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hX : Tendsto X (𝓝[<] σ) (𝓝 L)) (x : ℕ → ℝ → ι → ℝ) (τ : ℕ → ℝ)
    (hτ : Tendsto τ atTop (𝓝 σ)) (hτle : ∀ k, τ k ≤ σ)
    (hx : ∀ k, Continuous (x k)) (hEq : ∀ k, EqOn X (x k) (Ico 0 (τ k))) :
    Tendsto (fun k => x k (τ k)) atTop (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hBallEv := (Metric.tendsto_nhds.mp hX) (ε/2) (half_pos hε)
  obtain ⟨U,hU,hSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hBallEv
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hU
  let a := max 0 (σ-δ)
  have ha : a < σ := max_lt hσ (sub_lt_self _ hδ)
  have hLt : ∀ᶠ k in atTop, a < τ k := (tendsto_order.mp hτ).1 a ha
  filter_upwards [hLt] with k hk
  let S : Set ℝ := {t | dist (x k t) L ≤ ε/2}
  have hS : IsClosed S := isClosed_le ((hx k).dist continuous_const) continuous_const
  have hSS : Ioo a (τ k) ⊆ S := by
    intro t ht
    have ht₀ : 0 ≤ t := (le_max_left (0:ℝ) (σ-δ)).trans ht.1.le
    have htσ : t < σ := ht.2.trans_le (hτle k)
    have htB : t ∈ Metric.ball σ δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr htσ)]
      have h := (le_max_right (0:ℝ) (σ-δ)).trans_lt ht.1
      linarith only [h]
    have htC : dist (X t) L < ε/2 := hSub ⟨hBall htB,htσ⟩
    change dist (x k t) L ≤ ε/2
    rw [← hEq k ⟨ht₀,ht.2⟩]
    exact htC.le
  have hEnd := closure_minimal hSS hS
  rw [closure_Ioo hk.ne] at hEnd
  exact (hEnd (right_mem_Icc.mpr hk.le)).trans_lt (half_lt_self hε)

end LevyProbe
