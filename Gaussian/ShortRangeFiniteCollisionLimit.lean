module

public import Gaussian.DysonClusterCollidingBoundary
public import Gaussian.ShortRangeCompensatedPrefix
public import Gaussian.ShortRangeConsistentPrefix
import Mathlib.Topology.Order.MonotoneConvergence

/-! An unsuccessful nested capped flow has a finite ordered limit with a repeated adjacent pair. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Interval Topology

namespace LevyProbe

/-- On bounded compatible prefixes, one exact reciprocal equation holds
throughout the open lifetime. If each small cap exits by reaching its gap,
the finite left limit realizes a genuine collision. -/
theorem exists_shortRange_finiteCollisionLimit {n : ℕ} {N : ℝ} (hN : 0 < N)
    (C : Fin (n+1) → Fin (n+1) → ℝ) (hc : ∀ i j, 0 ≤ C i j)
    (hSym : ∀ i j, C j i = C i j)
    (x : ℕ → ℝ → Fin (n+1) → ℝ) (W : ℝ → Fin (n+1) → ℝ) (hW : Continuous W)
    (τ γ : ℕ → ℝ) (hτ : Monotone τ) (hBound : BddAbove (range τ)) (hPos : 0 < sSup (range τ))
    (hγ : Tendsto γ atTop (𝓝 0)) (hx : ∀ k, Continuous (x k))
    (hSame : ∀ {k l : ℕ}, k ≤ l → EqOn (x k) (x l) (Ico 0 (τ k)))
    (hOrder : ∀ k t, t ∈ Ico 0 (τ k) → StrictMono (x k t))
    {R : ℝ} (hPosBound : ∀ k t, t ∈ Ico 0 (τ k) → ∀ i, |x k t i-W t i| ≤ R)
    (hFlow : ∀ k a b, a ∈ Ioo 0 (τ k) → b ∈ Ioo 0 (τ k) → a ≤ b → ∀ i,
      (x k b i-W b i)-(x k a i-W a i) = ∫ s in a..b, N⁻¹*(∑ j, C i j/(x k s i-x k s j)))
    (hExit : ∀ᶠ k in atTop, ∃ i : Fin n,
      x k (τ k) i.succ-x k (τ k) i.castSucc = γ k) :
    let σ := sSup (range τ)
    ∃ (X : ℝ → Fin (n+1) → ℝ) (L : Fin (n+1) → ℝ),
      ContinuousOn X (Ico 0 σ) ∧ (∀ k, EqOn X (x k) (Ico 0 (τ k))) ∧
      (∀ t ∈ Ico 0 σ, StrictMono (X t)) ∧ Tendsto X (𝓝[<] σ) (𝓝 L) ∧
      Monotone L ∧ ∃ i : Fin n, L i.castSucc = L i.succ := by
  intro σ
  obtain ⟨X,hX,hEq⟩ := exists_continuousOn_shortRange_consistentPrefix x τ hx hSame
  have hVisit {t : ℝ} (ht : t < σ) : ∃ k, t < τ k := by
    obtain ⟨_,⟨k,rfl⟩,hk⟩ := exists_lt_of_lt_csSup (range_nonempty τ) ht
    exact ⟨k,hk⟩
  have hXO (t : ℝ) (ht : t ∈ Ico 0 σ) : StrictMono (X t) := by
    obtain ⟨k,hk⟩ := hVisit ht.2
    rw [hEq k ⟨ht.1,hk⟩]
    exact hOrder k t ⟨ht.1,hk⟩
  have hXB (t : ℝ) (ht : t ∈ Ioo 0 σ) (i : Fin (n+1)) : |X t i-W t i| ≤ R := by
    obtain ⟨k,hk⟩ := hVisit ht.2
    rw [hEq k ⟨ht.1.le,hk⟩]
    exact hPosBound k t ⟨ht.1.le,hk⟩ i
  have hSub : Ioo 0 σ ⊆ Ico 0 σ := fun _ ht => ⟨ht.1.le,ht.2⟩
  have hXF (a : ℝ) (ha : a ∈ Ioo 0 σ) (b : ℝ) (hb : b ∈ Ioo 0 σ) (hab : a ≤ b) (i : Fin (n+1)) :
      (X b i-W b i)-(X a i-W a i) = ∫ s in a..b, N⁻¹*(∑ j, C i j/(X s i-X s j)) := by
    obtain ⟨k,hk⟩ := hVisit hb.2
    rw [hEq k ⟨hb.1.le,hk⟩,hEq k ⟨ha.1.le,hab.trans_lt hk⟩]
    rw [hFlow k a b ⟨ha.1,hab.trans_lt hk⟩ ⟨hb.1,hk⟩ hab i]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro s hs
    change N⁻¹*(∑ j, C i j/(x k s i-x k s j)) = N⁻¹*(∑ j, C i j/(X s i-X s j))
    rw [hEq k ⟨ha.1.le.trans hs.1,hs.2.trans_lt hk⟩]
  have hPr (S : Finset (Fin (n+1))) (hS : ∀ i ∈ S, ∀ j, j ≤ i → j ∈ S) :
      AntitoneOn (fun t => ∑ i ∈ S, (X t i-W t i)) (Ioo 0 σ) :=
    antitoneOn_shortRange_compensated_prefix hN C hc hSym X W (fun t ht => hXO t (hSub ht))
      (hX.mono hSub) hXF S hS
  obtain ⟨L,hL⟩ := exists_tendsto_shortRange_left_of_compensated_prefix hPos X W hW.continuousAt hXB hPr
  have hLeft : ∀ᶠ t in 𝓝[<] σ, Monotone (X t) := by
    filter_upwards [Ioo_mem_nhdsLT hPos] with t ht
    exact (hXO t (hSub ht)).monotone
  have hLOrder : Monotone L := monotone_of_tendsto_ordered_vector hL hLeft
  have hτLimit : Tendsto τ atTop (𝓝 σ) := tendsto_atTop_ciSup hτ hBound
  have hτLe (k : ℕ) : τ k ≤ σ := le_ciSup hBound k
  have hStop := tendsto_shortRange_cap_boundary_values hPos hL x τ hτLimit hτLe hx hEq
  exact ⟨X,L,hX,hEq,hXO,hL,hLOrder,exists_eq_adjacent_of_tendsto_cap_gaps hStop hLOrder hγ hExit⟩

end LevyProbe
