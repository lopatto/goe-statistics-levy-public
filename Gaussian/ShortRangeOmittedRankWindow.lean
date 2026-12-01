module

public import Gaussian.ShortRangeOmittedRankMatches
public import Mathlib.Data.Nat.Dist

/-! Finite-index implementation of the central and omitted rank windows. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- Index the ordered finite array by its consecutive integer ranks. A later choice
of origin translates all these ranks by the same integer. -/
def shortRangeFinRankEmbedding (n : ℕ) : Fin n ↪ ℤ := by
  refine ⟨fun j => (j.val:ℤ),?_⟩
  intro i j h
  apply Fin.ext
  change (i.val:ℤ) = (j.val:ℤ) at h
  exact_mod_cast h

@[simp] theorem shortRangeFinRankEmbedding_apply {n : ℕ} (j : Fin n) :
    shortRangeFinRankEmbedding n j = (j.val:ℤ) := rfl

/-- The central rank indices map bijectively to their exact consecutive integer interval,
and its omitted subwindow is the union of the two consecutive tails. -/
theorem shortRangeOmitted_finRank_windows {n : ℕ} {a l r b : ℤ}
    (h₀ : 0 ≤ a) (ha : a ≤ l-1) (hlr : l ≤ r) (hb : r ≤ b) (hn : b < n) :
    let K := (Finset.univ : Finset (Fin n)).filter (fun j => (j.val:ℤ) < l ∨ r < (j.val:ℤ))
    let Q := (Finset.univ : Finset (Fin n)).filter (fun j => a < (j.val:ℤ) ∧ (j.val:ℤ) ≤ b)
    (Finset.univ \ Q ⊆ K) ∧
      Q.map (shortRangeFinRankEmbedding n) = Finset.Ioc a b ∧
      (K ∩ Q).map (shortRangeFinRankEmbedding n) = Finset.Ioc a (l-1) ∪ Finset.Ioc r b := by
  intro K Q
  have hQ (j : Fin n) : j ∈ Q ↔ a < (j.val:ℤ) ∧ (j.val:ℤ) ≤ b := by simp [Q]
  have hK (j : Fin n) : j ∈ K ↔ (j.val:ℤ) < l ∨ r < (j.val:ℤ) := by simp [K]
  have hLift (j : ℤ) (hLo : a < j) (hHi : j ≤ b) : ∃ j' : Fin n, (j'.val:ℤ) = j := by
    have hj : 0 ≤ j := h₀.trans hLo.le
    let j' : Fin n := ⟨j.toNat,by omega⟩
    exact ⟨j',Int.toNat_of_nonneg hj⟩
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have hh := (Finset.mem_sdiff.1 hj).2
    rw [hQ] at hh
    exact (hK j).2 (by omega)
  · ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.1 hj
      exact Finset.mem_Ioc.2 ((hQ i).1 hi)
    · intro hj
      obtain ⟨hLo,hHi⟩ := Finset.mem_Ioc.1 hj
      obtain ⟨i,hi⟩ := hLift j hLo hHi
      exact Finset.mem_map.2 ⟨i,(hQ i).2 ⟨by omega,by omega⟩,hi⟩
  · ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.1 hj
      simp only [shortRangeFinRankEmbedding_apply]
      obtain ⟨hiK,hiQ⟩ := Finset.mem_inter.1 hi
      have h := (hQ i).1 hiQ
      rcases (hK i).1 hiK with hL | hR
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_Ioc.2 ⟨h.1,by omega⟩))
      · exact Finset.mem_union.2 (Or.inr (Finset.mem_Ioc.2 ⟨hR,h.2⟩))
    · intro hj
      simp only [Finset.mem_union,Finset.mem_Ioc] at hj
      obtain ⟨i,hi⟩ := hLift j (by omega) (by omega)
      have hiQ : i ∈ Q := (hQ i).2 ⟨by omega,by omega⟩
      have hiK : i ∈ K := (hK i).2 (by omega)
      exact Finset.mem_map.2 ⟨i,Finset.mem_inter.2 ⟨hiK,hiQ⟩,hi⟩

/-- On a bulk row the retained mask is exactly the distance cutoff, with zero self
interaction. The diagonal can be removed when applying separation to omitted ranks. -/
theorem sum_shortRangeMask_compl_eq_outside_rank_interval {n : ℕ}
    (J : Fin n → Finset (Fin n)) (v : Fin n → ℝ) (i : Fin n) (k : ℕ)
    (hJ : ∀ j, j ∈ J i ↔ i ≠ j ∧ Nat.dist i.val j.val ≤ k) :
    let K := (Finset.univ : Finset (Fin n)).filter (fun j =>
      (j.val:ℤ) < (i.val:ℤ)-k ∨ (i.val:ℤ)+k < (j.val:ℤ))
    (∑ j ∈ Finset.univ \ J i, (v i-v j)⁻¹) = ∑ j ∈ K, (v i-v j)⁻¹ := by
  intro K
  have hDist (j : Fin n) : j ∈ K ↔ k < Nat.dist i.val j.val := by
    simp only [K,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases le_total i.val j.val with hi | hj
    · rw [Nat.dist_eq_sub_of_le hi]
      omega
    · rw [Nat.dist_eq_sub_of_le_right hj]
      omega
  have hi : i ∉ K := by simp [hDist]
  have hK : Finset.univ \ J i = insert i K := by
    ext j
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,hJ,Finset.mem_insert,hDist,not_and_or,not_le]
    simp [eq_comm]
  rw [hK,Finset.sum_insert hi,sub_self,inv_zero,zero_add]

end LevyProbe
