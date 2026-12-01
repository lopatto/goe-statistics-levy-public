module

public import Gaussian.ShortRangeIndexMaskBridges
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Near and annular reciprocal gaps of the actual shortened Dyson mask. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators

namespace LevyProbe

/-- The masked reciprocal gap in the shortened particle force. -/
def shortRangeIndexInverseGap {n : ℕ} (left right radius : ℕ) (z : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if shortRangeIndexAdjacent left right radius i j then (z i-z j)⁻¹ else 0

/-- The reciprocal gap of an edge retained only by the larger mask. -/
def shortRangeIndexAnnularInverseGap {n : ℕ} (left right small large : ℕ) (z : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if shortRangeIndexAdjacent left right large i j ∧ ¬shortRangeIndexAdjacent left right small i j then
    (z i-z j)⁻¹ else 0

theorem shortRangeIndexInverseGap_antisymm {n : ℕ} (left right radius : ℕ) (z : Fin n → ℝ) (i j : Fin n) :
    shortRangeIndexInverseGap left right radius z j i = -shortRangeIndexInverseGap left right radius z i j := by
  by_cases h : shortRangeIndexAdjacent left right radius i j
  · have h' := (shortRangeIndexAdjacent_comm left right radius i j).mp h
    simp only [shortRangeIndexInverseGap,ite_eq_left h,ite_eq_left h']
    rw [show z j-z i = -(z i-z j) by ring,inv_neg]
  · have h' : ¬shortRangeIndexAdjacent left right radius j i := fun hj =>
      h ((shortRangeIndexAdjacent_comm left right radius i j).mpr hj)
    simp only [shortRangeIndexInverseGap,ite_eq_right h,ite_eq_right h',neg_zero]

theorem shortRangeIndexInverseGap_mul_gap {n : ℕ} {left right radius : ℕ} {z : Fin n → ℝ} {i j : Fin n}
    (h : shortRangeIndexInverseGap left right radius z i j ≠ 0) :
    shortRangeIndexInverseGap left right radius z i j*(z i-z j) = 1 := by
  unfold shortRangeIndexInverseGap at h ⊢
  split at h
  · rename_i hi
    rw [ite_eq_left hi]
    exact inv_mul_cancel₀ (fun he => h (by rw [he,inv_zero]))
  · exact (h rfl).elim

theorem shortRangeIndexInverseGap_sq {n : ℕ} (left right radius : ℕ) (scale : ℝ) (z : Fin n → ℝ)
    (i j : Fin n) : scale*(shortRangeIndexInverseGap left right radius z i j)^2 =
      shortRangeIndexRate left right radius scale z i j := by
  unfold shortRangeIndexInverseGap shortRangeIndexRate
  split <;> simp only [inv_pow,zero_pow (by decide : 2 ≠ 0),mul_zero]

theorem shortRangeIndexAnnularInverseGap_sq {n : ℕ} (left right small large : ℕ) (scale : ℝ)
    (z : Fin n → ℝ) (i j : Fin n) : scale*(shortRangeIndexAnnularInverseGap left right small large z i j)^2 =
      shortRangeIndexDiscardedRate left right small large scale z i j := by
  unfold shortRangeIndexAnnularInverseGap shortRangeIndexDiscardedRate
  split <;> simp only [inv_pow,zero_pow (by decide : 2 ≠ 0),mul_zero]

theorem shortRangeIndexInverseGap_eq_near_add_annular {n : ℕ} {left right small large : ℕ} (hRadius : small ≤ large)
    (z : Fin n → ℝ) (i j : Fin n) : shortRangeIndexInverseGap left right large z i j =
      shortRangeIndexInverseGap left right small z i j+shortRangeIndexAnnularInverseGap left right small large z i j := by
  by_cases hs : shortRangeIndexAdjacent left right small i j
  · have hl := shortRangeIndexAdjacent_mono hRadius hs
    simp [shortRangeIndexInverseGap,shortRangeIndexAnnularInverseGap,hs,hl]
  · by_cases hl : shortRangeIndexAdjacent left right large i j <;>
      simp [shortRangeIndexInverseGap,shortRangeIndexAnnularInverseGap,hs,hl]

theorem shortRangeIndexNeighbor_card_le_bulk {n left right radius : ℕ} {i : Fin n}
    (hi : i.val ∈ Icc left right) : (shortRangeIndexNeighbors left right radius i).card ≤ 2*radius+1 := by
  let e : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  let J := shortRangeIndexNeighbors left right radius i
  have hSub : J.map e ⊆ Finset.Icc (i.val-radius) (i.val+radius) := by
    intro d hd
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hd
    have hDist := (mem_shortRangeIndexNeighbors_of_bulk hi j).mp hj |>.2
    rw [Finset.mem_Icc]
    change i.val-radius ≤ j.val ∧ j.val ≤ i.val+radius
    rcases le_total i.val j.val with h | h
    · rw [Nat.dist_eq_sub_of_le h] at hDist
      omega
    · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h] at hDist
      omega
  have hCard : (J.map e).card ≤ (Finset.Icc (i.val-radius) (i.val+radius)).card := Finset.card_le_card hSub
  rw [Finset.card_map,Nat.card_Icc] at hCard
  exact hCard.trans (by omega)

/-- The near nonzero gap support has at most the exact neighbor count. -/
theorem card_shortRangeIndexInverseGap_ne_zero_le {n : ℕ} (left right radius : ℕ) (z : Fin n → ℝ) (i : Fin n) :
    (Finset.univ.filter (fun j => shortRangeIndexInverseGap left right radius z i j ≠ 0)).card ≤
      (shortRangeIndexNeighbors left right radius i).card := by
  apply Finset.card_le_card
  intro j hj
  apply (mem_shortRangeIndexNeighbors _ _ _ _ _).2
  by_contra h
  exact (Finset.mem_filter.1 hj).2 (by simp only [shortRangeIndexInverseGap,ite_eq_right h])

/-- The split reciprocal masks give the exact actual masked diffusion rate. -/
theorem shortRangeIndexRate_eq_comparison_reciprocals {n left right small large : ℕ}
    (hRadius : small ≤ large) (scale : ℝ) (z : Fin n → ℝ) :
    shortRangeIndexRate left right large scale z = fun i j =>
      scale*((shortRangeIndexInverseGap left right small z i j)^2+
        (shortRangeIndexAnnularInverseGap left right small large z i j)^2) := by
  funext i j
  simp only [mul_add,shortRangeIndexInverseGap_sq,shortRangeIndexAnnularInverseGap_sq]
  exact shortRangeIndexRate_eq_small_add_discarded hRadius scale z i j

/-- The actual reciprocal drift sum can be written over the full rank set. -/
theorem sum_shortRangeIndexInverseGap_eq_neighbors {n : ℕ} (left right radius : ℕ) (z : Fin n → ℝ) (i : Fin n) :
    (∑ j, shortRangeIndexInverseGap left right radius z i j) =
      ∑ j ∈ shortRangeIndexNeighbors left right radius i, (z i-z j)⁻¹ := by
  simp only [shortRangeIndexInverseGap,shortRangeIndexNeighbors,Finset.sum_filter]

end LevyProbe
