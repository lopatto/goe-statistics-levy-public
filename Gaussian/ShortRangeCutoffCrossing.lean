module

public import Gaussian.ShortRangeReflectedMask
public import Gaussian.ShortRangeKernelPrefix

/-! Extending bulk-anchor tails to both directions of the actual cutoff kernel. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped Matrix

namespace LevyProbe

/-- The finite equation also restricts after its earliest start time. -/
theorem ShortRangeKernelOn.restrict_start {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rate : ℝ → ι → ι → ℝ} {a c b : ℝ} {U : ℝ → ℝ → Matrix ι ι ℝ}
    (hU : ShortRangeKernelOn rate a b U) (hac : a ≤ c) : ShortRangeKernelOn rate c b U := by
  exact ⟨fun s hs => hU.initial s (Icc_subset_Icc_left hac hs),
    fun s hs j => hU.solution s (Icc_subset_Icc_left hac hs) j⟩

/-- `universalityperturbation2`: tails from the bulk anchors extend to
an entry straddling either direction of a buffer. Only times up to the
particular observation time occur in the tail input. -/
theorem ShortRangeKernelOn.abs_entry_le_of_cutoff_anchor_tails {n : ℕ} {a b : ℝ}
    {z : ℝ → Fin n → ℝ} {U : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (bulkLeft bulkRight : Fin n) {cutoff speedRadius : ℕ} {scale : ℝ} (hScale : 0 ≤ scale)
    (hU : ShortRangeKernelOn (fun t => shortRangeIndexRate bulkLeft.val bulkRight.val cutoff scale (z t)) a b U)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (l r i j : Fin n) (hl : l ∈ Icc bulkLeft bulkRight) (hr : r ∈ Icc bulkLeft bulkRight)
    (hlr : l ≤ r) (hRadius : cutoff ≤ speedRadius) (hFar : speedRadius < Nat.dist l.val r.val)
    (hSide : (i ≤ l ∧ r ≤ j) ∨ (r ≤ i ∧ j ≤ l)) {leakage : ℝ} (hLeak : 0 ≤ leakage)
    (hBulk : ∀ u ∈ Icc s t, ∀ k ∈ Icc bulkLeft bulkRight,
      speedRadius - cutoff < Nat.dist k.val j.val → U s u k j ≤ leakage) : |U s t i j| ≤ leakage := by
  let radius := speedRadius-cutoff
  have hWide : l.val+cutoff+radius < r.val := by
    rw [Nat.dist_eq_sub_of_le hlr] at hFar
    dsimp only [radius]
    omega
  have hU' := hU.restrict_end ht.2
  have hs' : s ∈ Icc a t := ⟨hs.1,ht.1⟩
  have ht' : t ∈ Icc s t := ⟨ht.1,le_rfl⟩
  rcases hSide with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · exact hU'.abs_entry_le_of_bulk_buffered_corridor
      (fun u _ => shortRangeIndexRate_comm bulkLeft.val bulkRight.val cutoff scale (z u))
      (fun u _ => shortRangeIndexRate_nonneg bulkLeft.val bulkRight.val cutoff hScale (z u))
      hs' ht' bulkLeft bulkRight l r i j hl hr hi hj cutoff radius hWide hLeak
      (fun _ _ _ _ => shortRangeIndexRate_crossing_support hl.1 hl.2) hBulk
  · exact ShortRangeKernelOn.abs_entry_le_of_reflected_cutoff_corridor bulkLeft bulkRight cutoff hScale hU'
      hs' ht' l r i j hl hr hi hj radius hWide hLeak hBulk

end LevyProbe
