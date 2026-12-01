module

public import Gaussian.ShortRangeKernelReflection
public import Gaussian.ShortRangeCutoffAdjacency

/-! Reflection of the LSY cutoff mask and of the strictly ordered particle coordinates. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped Matrix

namespace LevyProbe

variable {n : ℕ}

/-- Under reflection the short edges remain short and the two exterior
blocks interchange. -/
theorem shortRangeIndexAdjacent_rev (left right : Fin n) (radius : ℕ) (i j : Fin n) :
    shortRangeIndexAdjacent right.rev.val left.rev.val radius i.rev j.rev ↔
      shortRangeIndexAdjacent left.val right.val radius i j := by
  change i.rev ≠ j.rev ∧ (Nat.dist i.rev.val j.rev.val ≤ radius ∨
      (i.rev < right.rev ∧ j.rev < right.rev) ∨ (left.rev < i.rev ∧ left.rev < j.rev)) ↔
    i ≠ j ∧ (Nat.dist i.val j.val ≤ radius ∨ (i < left ∧ j < left) ∨ (right < i ∧ right < j))
  simp only [ne_eq, Fin.rev_inj, nat_dist_fin_rev, Fin.rev_lt_rev]
  exact and_congr Iff.rfl (or_congr Iff.rfl or_comm)

/-- Reversing the labels and the sign of the positions preserves strict order. -/
theorem strictMono_neg_fin_rev {z : Fin n → ℝ} (hz : StrictMono z) :
    StrictMono (fun i : Fin n => -z i.rev) :=
  fun _ _ hij => neg_lt_neg (hz (Fin.rev_lt_rev.mpr hij))

/-- `universalityperturbation2`: simultaneous reflection of the ordered
positions and cutoff mask relabels the reciprocal-square jump rates. -/
theorem shortRangeIndexRate_rev (left right : Fin n) (radius : ℕ) (scale : ℝ) (z : Fin n → ℝ)
    (i j : Fin n) :
    shortRangeIndexRate right.rev.val left.rev.val radius scale (fun k => -z k.rev) i j =
      shortRangeIndexRate left.val right.val radius scale z i.rev j.rev := by
  have h := shortRangeIndexAdjacent_rev left right radius i.rev j.rev
  simp only [Fin.rev_rev] at h
  simp only [shortRangeIndexRate, h, neg_sub_neg, sub_sq_comm]

/-- The reflected cutoff can only cross a bulk pivot by a short edge. -/
theorem shortRangeIndexAdjacent_reflected_crossing_support {left right pivot : Fin n} {radius : ℕ}
    {i j : Fin n} (hLeft : left ≤ pivot) (hRight : pivot ≤ right)
    (hi : pivot ≤ i) (hj : j < pivot) (h : shortRangeIndexAdjacent left.val right.val radius i j) :
    pivot.val ≤ j.val + radius := by
  have hAdj := (shortRangeIndexAdjacent_rev left right radius i j).mpr h
  have h' := shortRangeIndexAdjacent_crossing_support (Fin.rev_le_rev.mpr hRight) (Fin.rev_le_rev.mpr hLeft)
    (Fin.rev_le_rev.mpr hi) (Fin.rev_lt_rev.mpr hj) hAdj
  have hjN := j.isLt
  have hpN := pivot.isLt
  simp only [Fin.val_rev] at h'
  omega

/-- Actual reciprocal-square rates inherit the reflected edge support. -/
theorem shortRangeIndexRate_reflected_crossing_support {left right pivot : Fin n} {radius : ℕ}
    {scale : ℝ} {z : Fin n → ℝ} {i j : Fin n} (hLeft : left ≤ pivot) (hRight : pivot ≤ right)
    (hi : pivot ≤ i) (hj : j < pivot) (h : shortRangeIndexRate left.val right.val radius scale z i j ≠ 0) :
    pivot.val ≤ j.val + radius := by
  have hAdj : shortRangeIndexAdjacent left.val right.val radius i j := by
    by_contra h'
    exact h (by simp only [shortRangeIndexRate, ite_eq_right h'])
  exact shortRangeIndexAdjacent_reflected_crossing_support hLeft hRight hi hj hAdj

/-- `universalityperturbation2`: the actual cutoff, including its dense
same-side exterior blocks, satisfies the reflected corridor estimate. -/
theorem ShortRangeKernelOn.abs_entry_le_of_reflected_cutoff_corridor
    {a b : ℝ} {z : ℝ → Fin n → ℝ} {U : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (bulkLeft bulkRight : Fin n) (buffer : ℕ) {scale : ℝ} (hScale : 0 ≤ scale)
    (hU : ShortRangeKernelOn (fun t => shortRangeIndexRate bulkLeft.val bulkRight.val buffer scale (z t)) a b U)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (l r i j : Fin n) (hl : l ∈ Icc bulkLeft bulkRight) (hr : r ∈ Icc bulkLeft bulkRight)
    (hi : r ≤ i) (hj : j ≤ l) (radius : ℕ) (hWide : l.val + buffer + radius < r.val)
    {leakage : ℝ} (hLeak : 0 ≤ leakage)
    (hBulk : ∀ u ∈ Icc s b, ∀ k ∈ Icc bulkLeft bulkRight,
      radius < Nat.dist k.val j.val → U s u k j ≤ leakage) : |U s t i j| ≤ leakage :=
  hU.abs_entry_le_of_bulk_reflected_corridor
    (fun u _ => shortRangeIndexRate_comm bulkLeft.val bulkRight.val buffer scale (z u))
    (fun u _ => shortRangeIndexRate_nonneg bulkLeft.val bulkRight.val buffer hScale (z u))
    hs ht bulkLeft bulkRight l r i j hl hr hi hj buffer radius hWide hLeak
    (fun _ _ _ _ => shortRangeIndexRate_reflected_crossing_support hr.1 hr.2) hBulk

end LevyProbe
