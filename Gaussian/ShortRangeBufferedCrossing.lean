module

public import Gaussian.ShortRangeBoundaryMaximum
public import Mathlib.Data.Nat.Dist

/-! Extending bulk finite speed across a cut with a short-range buffer. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- `universalityperturbation2`: bulk finite speed on a buffer bounds
a whole sided kernel crossing. Both endpoints of the queried entry
can be outside the bulk, and no uniform bound on individual rates
across the buffer is needed. -/
theorem ShortRangeKernelOn.abs_entry_le_of_buffer_tail {n : ℕ}
    {rate : ℝ → Fin n → Fin n → ℝ} {a b : ℝ} {U : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ t ∈ Icc a b, ∀ i j, rate t i j = rate t j i)
    (hNonneg : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ rate t i j)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (pivot buffer radius : ℕ) (i j : Fin n) (hi : i.val ≤ pivot) (hj : pivot + buffer + radius < j.val)
    {leakage : ℝ} (hLeakage : 0 ≤ leakage)
    (hSupport : ∀ u ∈ Icc s b, ∀ k l : Fin n, k.val ≤ pivot → pivot < l.val → rate u k l ≠ 0 →
      l.val ≤ pivot + buffer)
    (hBulk : ∀ u ∈ Icc s b, ∀ k : Fin n, pivot < k.val → k.val ≤ pivot + buffer →
      radius < Nat.dist k.val j.val → U s u k j ≤ leakage) :
    |U s t i j| ≤ leakage := by
  let region : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.val ≤ pivot)
  have hRegion : i ∈ region := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have hJ : j ∉ region := by
    intro h
    have hle := (Finset.mem_filter.mp h).2
    omega
  rw [abs_of_nonneg (hU.nonneg hSym hNonneg hs ht i j)]
  apply hU.entry_le_of_boundary hSym hNonneg hs ht region hRegion hJ hLeakage
  intro u hu k hk l hl hRate
  have hk' : k.val ≤ pivot := (Finset.mem_filter.mp hk).2
  have hl' : pivot < l.val := lt_of_not_ge (fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hBound := hSupport u hu k l hk' hl' hRate
  apply hBulk u hu l hl' hBound
  have hjl : l.val ≤ j.val := by omega
  rw [Nat.dist_eq_sub_of_le hjl]
  omega

/-- `universalityperturbation2`: a central short-range buffer extends
the bulk entry bound to a pair straddling a central corridor. This
supplies exactly the one-sided crossing input of the Duhamel estimate. -/
theorem ShortRangeKernelOn.abs_entry_le_of_bulk_buffered_corridor {n : ℕ}
    {rate : ℝ → Fin n → Fin n → ℝ} {a b : ℝ} {U : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ t ∈ Icc a b, ∀ i j, rate t i j = rate t j i)
    (hNonneg : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ rate t i j)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (bulkLeft bulkRight l r i j : Fin n) (hl : l ∈ Icc bulkLeft bulkRight)
    (hr : r ∈ Icc bulkLeft bulkRight) (hi : i ≤ l) (hj : r ≤ j)
    (buffer radius : ℕ) (hWide : l.val + buffer + radius < r.val)
    {leakage : ℝ} (hLeakage : 0 ≤ leakage)
    (hSupport : ∀ u ∈ Icc s b, ∀ k m : Fin n, k ≤ l → l < m → rate u k m ≠ 0 →
      m.val ≤ l.val + buffer)
    (hBulk : ∀ u ∈ Icc s b, ∀ k ∈ Icc bulkLeft bulkRight,
      radius < Nat.dist k.val j.val → U s u k j ≤ leakage) :
    |U s t i j| ≤ leakage := by
  apply hU.abs_entry_le_of_buffer_tail hSym hNonneg hs ht l.val buffer radius i j hi
    (hWide.trans_le hj) hLeakage hSupport
  intro u hu k hk hBuf hDist
  have hLeft : bulkLeft ≤ k := hl.1.trans hk.le
  have hRight : k ≤ bulkRight := by
    apply le_trans (b := r) _ hr.2
    change k.val ≤ r.val
    omega
  exact hBulk u hu k ⟨hLeft, hRight⟩ hDist

end LevyProbe
