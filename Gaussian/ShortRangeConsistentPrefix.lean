module

public import Gaussian.ShortRangeCompensatedLimit

/-! Joining continuously compatible capped prefixes before their limiting exit time. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- The original path on the open lifetime interval is obtained by choosing
any cap whose exit is later than the requested time. -/
theorem exists_continuousOn_shortRange_consistentPrefix {ι : Type*} [Fintype ι]
    (x : ℕ → ℝ → ι → ℝ) (τ : ℕ → ℝ)
    (hx : ∀ k, Continuous (x k))
    (hAgree : ∀ {k l : ℕ}, k ≤ l → EqOn (x k) (x l) (Ico 0 (τ k))) :
    ∃ X : ℝ → ι → ℝ, ContinuousOn X (Ico 0 (sSup (range τ))) ∧
      ∀ k, EqOn X (x k) (Ico 0 (τ k)) := by
  classical
  let chooseCap (t : ℝ) : ℕ := if h : ∃ k, t < τ k then Nat.find h else 0
  let X (t : ℝ) := x (chooseCap t) t
  have hSame (k : ℕ) : EqOn X (x k) (Ico 0 (τ k)) := by
    intro t ht
    have h : ∃ l, t < τ l := ⟨k,ht.2⟩
    have hle : Nat.find h ≤ k := Nat.find_min' h ht.2
    have hlt : t < τ (Nat.find h) := Nat.find_spec h
    unfold X chooseCap
    rw [dite_eq_left h]
    exact hAgree hle ⟨ht.1,hlt⟩
  refine ⟨X,?_,hSame⟩
  intro t ht
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := exists_lt_of_lt_csSup (range_nonempty τ) ht.2
  have hEq : X =ᶠ[𝓝[Ico 0 (sSup (range τ))] t] x k := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hk)] with s hs hs'
    exact hSame k ⟨hs.1,hs'⟩
  have htEq := hSame k ⟨ht.1,hk⟩
  exact (hx k).continuousWithinAt.congr_of_eventuallyEq hEq htEq

end LevyProbe
