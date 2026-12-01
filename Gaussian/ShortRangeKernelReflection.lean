module

public import Gaussian.ShortRangeBufferedCrossing
public import Mathlib.Data.Fin.Rev
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Relabelled kernels and the reflected bulk-corridor comparison. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators Matrix

namespace LevyProbe

/-- A finite evolution is unchanged by a common relabelling of rows and
columns. The rate and the initial unit vector use the same relabelling. -/
theorem ShortRangeKernelOn.relabel {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {rate : ℝ → ι → ι → ℝ} {a b : ℝ} {U : ℝ → ℝ → Matrix ι ι ℝ}
    (hU : ShortRangeKernelOn rate a b U) (e : κ ≃ ι) :
    ShortRangeKernelOn (fun t i j => rate t (e i) (e j)) a b
      (fun s t i j => U s t (e i) (e j)) := by
  constructor
  · intro s hs
    ext i j
    rw [hU.initial s hs]
    simp only [Matrix.one_apply, Equiv.apply_eq_iff_eq]
  · intro s hs j t ht
    apply hasDerivWithinAt_pi.mpr
    intro i
    have h := hasDerivWithinAt_pi.mp (hU.solution s hs (e j) t ht) (e i)
    convert h using 1
    simp only [shortRangeGenerator]
    exact Equiv.sum_comp e (fun k => rate t (e i) k * (U s t k (e j) - U s t (e i) (e j)))

/-- Reflection preserves the label distance of every pair. -/
theorem nat_dist_fin_rev {n : ℕ} (i j : Fin n) : Nat.dist i.rev.val j.rev.val = Nat.dist i.val j.val := by
  have hi := i.isLt
  have hj := j.isLt
  unfold Nat.dist
  simp only [Fin.val_rev]
  omega

/-- `universalityperturbation2`: the reflected maximum principle extends
bulk crossings to entries with a right-side target and a left-side
source. The cutoff condition bounds only the first crossing edge. -/
theorem ShortRangeKernelOn.abs_entry_le_of_bulk_reflected_corridor {n : ℕ}
    {rate : ℝ → Fin n → Fin n → ℝ} {a b : ℝ} {U : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ t ∈ Icc a b, ∀ i j, rate t i j = rate t j i)
    (hNonneg : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ rate t i j)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (bulkLeft bulkRight l r i j : Fin n) (hl : l ∈ Icc bulkLeft bulkRight)
    (hr : r ∈ Icc bulkLeft bulkRight) (hi : r ≤ i) (hj : j ≤ l)
    (buffer radius : ℕ) (hWide : l.val + buffer + radius < r.val)
    {leakage : ℝ} (hLeakage : 0 ≤ leakage)
    (hSupport : ∀ u ∈ Icc s b, ∀ k m : Fin n, r ≤ k → m < r → rate u k m ≠ 0 →
      r.val ≤ m.val + buffer)
    (hBulk : ∀ u ∈ Icc s b, ∀ k ∈ Icc bulkLeft bulkRight,
      radius < Nat.dist k.val j.val → U s u k j ≤ leakage) :
    |U s t i j| ≤ leakage := by
  let reflected := hU.relabel Fin.revPerm
  have hSym' (u : ℝ) (hu : u ∈ Icc a b) (k m : Fin n) : rate u k.rev m.rev = rate u m.rev k.rev :=
    hSym u hu _ _
  have hRate' (u : ℝ) (hu : u ∈ Icc a b) (k m : Fin n) : 0 ≤ rate u k.rev m.rev :=
    hNonneg u hu _ _
  have hL : r.rev ∈ Icc bulkRight.rev bulkLeft.rev :=
    ⟨Fin.rev_le_rev.mpr hr.2, Fin.rev_le_rev.mpr hr.1⟩
  have hR : l.rev ∈ Icc bulkRight.rev bulkLeft.rev :=
    ⟨Fin.rev_le_rev.mpr hl.2, Fin.rev_le_rev.mpr hl.1⟩
  have hWide' : r.rev.val + buffer + radius < l.rev.val := by
    have hlN := l.isLt
    have hrN := r.isLt
    simp only [Fin.val_rev]
    omega
  have hSupport' (u : ℝ) (hu : u ∈ Icc s b) (k m : Fin n) (hk : k ≤ r.rev) (hm : r.rev < m)
      (hne : rate u k.rev m.rev ≠ 0) : m.val ≤ r.rev.val + buffer := by
    have hk' : r ≤ k.rev := by simpa only [Fin.rev_rev] using Fin.rev_le_rev.mpr hk
    have hm' : m.rev < r := by simpa only [Fin.rev_rev] using Fin.rev_lt_rev.mpr hm
    have h := hSupport u hu k.rev m.rev hk' hm' hne
    have hmN := m.isLt
    have hrN := r.isLt
    simp only [Fin.val_rev] at h ⊢
    omega
  have hBulk' (u : ℝ) (hu : u ∈ Icc s b) (k : Fin n) (hk : k ∈ Icc bulkRight.rev bulkLeft.rev)
      (hd : radius < Nat.dist k.val j.rev.val) : U s u k.rev j ≤ leakage := by
    have h₁ : bulkLeft ≤ k.rev := by simpa only [Fin.rev_rev] using Fin.rev_le_rev.mpr hk.2
    have h₂ : k.rev ≤ bulkRight := by simpa only [Fin.rev_rev] using Fin.rev_le_rev.mpr hk.1
    have hD : radius < Nat.dist k.rev.val j.val := by
      rw [← Fin.rev_rev j, nat_dist_fin_rev]
      exact hd
    exact hBulk u hu k.rev ⟨h₁, h₂⟩ hD
  have h := reflected.abs_entry_le_of_bulk_buffered_corridor hSym' hRate' hs ht
    bulkRight.rev bulkLeft.rev r.rev l.rev i.rev j.rev hL hR (Fin.rev_le_rev.mpr hi) (Fin.rev_le_rev.mpr hj)
    buffer radius hWide' hLeakage hSupport' (fun u hu k hk hd => by
      simpa only [Fin.revPerm_apply, Fin.rev_rev] using hBulk' u hu k hk hd)
  simpa only [Fin.revPerm_apply, Fin.rev_rev] using h

end LevyProbe
