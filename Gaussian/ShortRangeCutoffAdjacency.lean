module

public import Gaussian.ShortRangeBufferedCrossing
import Mathlib.Tactic.Positivity

/-! The LSY short-range index cutoff and its same-side exterior blocks. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- `universalityperturbation2`: LSY v4's index cutoff, including the
same-side exterior interactions. The bulk labels lie in `left..right`. -/
def shortRangeIndexAdjacent {n : ℕ} (left right radius : ℕ) (i j : Fin n) : Prop :=
  i ≠ j ∧ (Nat.dist i.val j.val ≤ radius ∨ (i.val < left ∧ j.val < left) ∨
    (right < i.val ∧ right < j.val))

instance {n : ℕ} (left right radius : ℕ) : DecidableRel (@shortRangeIndexAdjacent n left right radius) :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ (Nat.dist i.val j.val ≤ radius ∨
    (i.val < left ∧ j.val < left) ∨ (right < i.val ∧ right < j.val))))

/-- The LSY keeping mask as a finite neighbor family for Dyson drift. -/
def shortRangeIndexNeighbors {n : ℕ} (left right radius : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (shortRangeIndexAdjacent left right radius i)

theorem shortRangeIndexAdjacent_comm {n : ℕ} (left right radius : ℕ) (i j : Fin n) :
    shortRangeIndexAdjacent left right radius i j ↔ shortRangeIndexAdjacent left right radius j i := by
  simp only [shortRangeIndexAdjacent, Nat.dist_comm i.val j.val]
  exact and_congr ne_comm (or_congr Iff.rfl (or_congr and_comm and_comm))

theorem shortRangeIndexAdjacent_mono {n : ℕ} {left right small large : ℕ} {i j : Fin n}
    (hRadius : small ≤ large) (h : shortRangeIndexAdjacent left right small i j) :
    shortRangeIndexAdjacent left right large i j :=
  ⟨h.1, h.2.imp (fun h => h.trans hRadius) id⟩

/-- `universalityperturbation2`: a cut in the bulk can only be crossed
by a short edge, since an exterior block lies wholly on one side. -/
theorem shortRangeIndexAdjacent_crossing_support {n : ℕ} {left right pivot radius : ℕ}
    {i j : Fin n} (hLeft : left ≤ pivot) (hRight : pivot ≤ right) (hi : i.val ≤ pivot)
    (hj : pivot < j.val) (h : shortRangeIndexAdjacent left right radius i j) :
    j.val ≤ pivot + radius := by
  rcases h.2 with hShort | hExterior | hExterior
  · rw [Nat.dist_eq_sub_of_le (hi.trans hj.le)] at hShort
    omega
  · have := hExterior.2
    omega
  · have := hExterior.1
    omega

/-- Difference between the two nested cutoff masks. -/
theorem shortRangeIndexAdjacent_discarded_dist {n : ℕ} {left right small large : ℕ}
    {i j : Fin n} (hLarge : shortRangeIndexAdjacent left right large i j)
    (hSmall : ¬shortRangeIndexAdjacent left right small i j) :
    small < Nat.dist i.val j.val ∧ Nat.dist i.val j.val ≤ large := by
  have hOuter : ¬((i.val < left ∧ j.val < left) ∨ (right < i.val ∧ right < j.val)) :=
    fun h => hSmall ⟨hLarge.1, Or.inr h⟩
  exact ⟨lt_of_not_ge (fun h => hSmall ⟨hLarge.1, Or.inl h⟩), hLarge.2.resolve_right hOuter⟩

/-- `universalityperturbation2`: reciprocal-square diffusion rates on
the LSY cutoff mask. -/
def shortRangeIndexRate {n : ℕ} (left right radius : ℕ) (scale : ℝ) (z : Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  if shortRangeIndexAdjacent left right radius i j then scale * ((z i - z j)^2)⁻¹ else 0

theorem shortRangeIndexRate_nonneg {n : ℕ} (left right radius : ℕ) {scale : ℝ}
    (hScale : 0 ≤ scale) (z : Fin n → ℝ) (i j : Fin n) :
    0 ≤ shortRangeIndexRate left right radius scale z i j := by
  unfold shortRangeIndexRate
  split
  · positivity
  · exact le_rfl

theorem shortRangeIndexRate_comm {n : ℕ} (left right radius : ℕ) (scale : ℝ)
    (z : Fin n → ℝ) (i j : Fin n) :
    shortRangeIndexRate left right radius scale z i j = shortRangeIndexRate left right radius scale z j i := by
  by_cases h : shortRangeIndexAdjacent left right radius i j
  · have h' := (shortRangeIndexAdjacent_comm left right radius i j).mp h
    simp [shortRangeIndexRate, h, h', sub_sq_comm]
  · have h' : ¬shortRangeIndexAdjacent left right radius j i :=
      fun h' => h ((shortRangeIndexAdjacent_comm left right radius i j).mpr h')
    simp [shortRangeIndexRate, h, h']

/-- `universalityperturbation2`: the LSY cutoff rates meet the buffer
support condition of the one-sided finite speed comparison. -/
theorem shortRangeIndexRate_crossing_support {n : ℕ} {left right pivot radius : ℕ}
    {scale : ℝ} {z : Fin n → ℝ} {i j : Fin n} (hLeft : left ≤ pivot) (hRight : pivot ≤ right)
    (hi : i.val ≤ pivot) (hj : pivot < j.val) (h : shortRangeIndexRate left right radius scale z i j ≠ 0) :
    j.val ≤ pivot + radius := by
  have hAdjacent : shortRangeIndexAdjacent left right radius i j := by
    by_contra h'
    exact h (by simp [shortRangeIndexRate, h'])
  exact shortRangeIndexAdjacent_crossing_support hLeft hRight hi hj hAdjacent

/-- The jump rates discarded when the index cutoff is shortened. -/
def shortRangeIndexDiscardedRate {n : ℕ} (left right small large : ℕ) (scale : ℝ)
    (z : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if shortRangeIndexAdjacent left right large i j ∧ ¬shortRangeIndexAdjacent left right small i j then
    scale * ((z i - z j)^2)⁻¹ else 0

theorem shortRangeIndexRate_eq_small_add_discarded {n : ℕ} {left right small large : ℕ}
    (hSize : small ≤ large) (scale : ℝ) (z : Fin n → ℝ) (i j : Fin n) :
    shortRangeIndexRate left right large scale z i j = shortRangeIndexRate left right small scale z i j +
      shortRangeIndexDiscardedRate left right small large scale z i j := by
  by_cases hs : shortRangeIndexAdjacent left right small i j
  · have hl := shortRangeIndexAdjacent_mono hSize hs
    simp [shortRangeIndexRate, shortRangeIndexDiscardedRate, hs, hl]
  · by_cases hl : shortRangeIndexAdjacent left right large i j <;>
      simp [shortRangeIndexRate, shortRangeIndexDiscardedRate, hs, hl]

theorem shortRangeIndexDiscardedRate_nonneg {n : ℕ} (left right small large : ℕ) {scale : ℝ}
    (hScale : 0 ≤ scale) (z : Fin n → ℝ) (i j : Fin n) :
    0 ≤ shortRangeIndexDiscardedRate left right small large scale z i j := by
  unfold shortRangeIndexDiscardedRate
  split
  · positivity
  · exact le_rfl

theorem shortRangeIndexDiscardedRate_ne_zero_dist {n : ℕ} {left right small large : ℕ}
    {scale : ℝ} {z : Fin n → ℝ} {i j : Fin n}
    (h : shortRangeIndexDiscardedRate left right small large scale z i j ≠ 0) :
    small < Nat.dist i.val j.val ∧ Nat.dist i.val j.val ≤ large := by
  have hMask : shortRangeIndexAdjacent left right large i j ∧ ¬shortRangeIndexAdjacent left right small i j := by
    by_contra h'
    exact h (by simp [shortRangeIndexDiscardedRate, h'])
  exact shortRangeIndexAdjacent_discarded_dist hMask.1 hMask.2

end LevyProbe
