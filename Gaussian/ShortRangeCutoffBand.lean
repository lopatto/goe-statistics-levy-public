module

public import Gaussian.ShortRangeExponentialMaskRow
public import Gaussian.ShortRangeSmoothCutoff

/-! Rigidity and plateau margins isolate the active cutoff band. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- All same-side exterior edges see one constant value when the cutoff lies between
interior guard labels. -/
theorem shortRange_cutoff_plateau_on_exterior {n : ℕ} {left right radius : ℕ}
    (x : Fin n → ℝ) (hOrder : Monotone x) (l r : Fin n) (hl : left ≤ l.val) (hr : r.val ≤ right)
    {ψ : ℝ → ℝ} {a b u v : ℝ} (hL : ∀ z ≤ a, ψ z = u) (hR : ∀ z ≥ b, ψ z = v)
    (hXL : x l ≤ a) (hXR : b ≤ x r) (i j : Fin n)
    (hEdge : shortRangeIndexAdjacent left right radius i j) (hFar : radius < Nat.dist i.val j.val) :
    ψ (x i) = ψ (x j) := by
  rcases hEdge.2.resolve_left hFar.not_ge with hLeft | hRight
  · rw [hL _ ((hOrder (hLeft.1.le.trans hl)).trans hXL), hL _ ((hOrder (hLeft.2.le.trans hl)).trans hXL)]
  · rw [hR _ (hXR.trans (hOrder (hr.trans hRight.1.le))), hR _ (hXR.trans (hOrder (hr.trans hRight.2.le)))]

/-- A band edge whose cutoff value changes has both endpoints in the enlarged rigidity band. -/
theorem shortRange_cutoff_affected_indices {n : ℕ} {radius outerLeft outerRight : ℕ}
    (x : Fin n → ℝ) (hOrder : Monotone x) (l r : Fin n)
    (hl : outerLeft+radius ≤ l.val) (hr : r.val+radius ≤ outerRight)
    {ψ : ℝ → ℝ} {a b u v : ℝ} (hL : ∀ z ≤ a, ψ z = u) (hR : ∀ z ≥ b, ψ z = v)
    (hXL : x l ≤ a) (hXR : b ≤ x r) (i j : Fin n)
    (hEdge : Nat.dist i.val j.val ≤ radius) (hDiff : ψ (x i) ≠ ψ (x j)) :
    i.val ∈ Icc outerLeft outerRight ∧ j.val ∈ Icc outerLeft outerRight := by
  have hOne (i j : Fin n) (he : Nat.dist i.val j.val ≤ radius) (hd : ψ (x i) ≠ ψ (x j)) :
      i.val ∈ Icc outerLeft outerRight := by
    have hj₁ := Nat.dist_tri_right i.val j.val
    have hj₂ := Nat.dist_tri_left' i.val j.val
    constructor
    · by_contra! hi
      have hli : i ≤ l := by change i.val ≤ l.val; omega
      have hlj : j ≤ l := by change j.val ≤ l.val; omega
      exact hd ((hL _ ((hOrder hli).trans hXL)).trans (hL _ ((hOrder hlj).trans hXL)).symm)
    · by_contra! hi
      have hri : r ≤ i := by change r.val ≤ i.val; omega
      have hrj : r ≤ j := by change r.val ≤ j.val; omega
      exact hd ((hR _ (hXR.trans (hOrder hri))).trans (hR _ (hXR.trans (hOrder hrj))).symm)
  exact ⟨hOne i j hEdge hDiff,hOne j i (by simpa only [Nat.dist_comm] using hEdge) hDiff.symm⟩

/-- Within the active band, the upper classical spacing and two rigidity errors bound the
particle edge, giving the small exponential difference required by the weighted estimate. -/
theorem abs_shortRange_cutoff_band_gap_le {n : ℕ} {radius outerLeft outerRight : ℕ}
    (x reference : Fin n → ℝ) (hOrder : Monotone x) (l r : Fin n)
    (hl : outerLeft+radius ≤ l.val) (hr : r.val+radius ≤ outerRight)
    {ψ : ℝ → ℝ} {a b u v S E : ℝ} (hL : ∀ z ≤ a, ψ z = u) (hR : ∀ z ≥ b, ψ z = v)
    (hXL : x l ≤ a) (hXR : b ≤ x r) (hS : 0 ≤ S)
    (hRigid : ∀ k : Fin n, k.val ∈ Icc outerLeft outerRight → |x k-reference k| ≤ E)
    (hRef : ∀ k l : Fin n, k.val ∈ Icc outerLeft outerRight → l.val ∈ Icc outerLeft outerRight →
      |reference k-reference l| ≤ S*(Nat.dist k.val l.val:ℝ))
    (i j : Fin n) (hEdge : Nat.dist i.val j.val ≤ radius) (hDiff : ψ (x i) ≠ ψ (x j)) :
    |x i-x j| ≤ S*(radius:ℝ)+2*E := by
  obtain ⟨hi,hj⟩ := shortRange_cutoff_affected_indices x hOrder l r hl hr hL hR hXL hXR i j hEdge hDiff
  calc
    |x i-x j| = |(x i-reference i)+(reference i-reference j)+(reference j-x j)| := by congr 1; ring
    _ ≤ |x i-reference i|+|reference i-reference j|+|reference j-x j| :=
      (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ E+S*(radius:ℝ)+E := add_le_add
      (add_le_add (hRigid i hi) ((hRef i j hi hj).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hEdge) hS)))
      (by rw [abs_sub_comm]; exact hRigid j hj)
    _ = _ := by ring

/-- Open plateau margins make the cutoff derivative vanish outside the guard labels. -/
theorem shortRange_cutoff_deriv_eq_zero_outside {n : ℕ} (x : Fin n → ℝ) (hOrder : Monotone x)
    (l r i : Fin n) {ψ : ℝ → ℝ} {a b u v : ℝ}
    (hL : ∀ z ≤ a, ψ z = u) (hR : ∀ z ≥ b, ψ z = v)
    (hXL : x l < a) (hXR : b < x r) (hi : i ≤ l ∨ r ≤ i) : deriv ψ (x i) = 0 := by
  rcases hi with hi | hi
  · have h : ψ =ᶠ[𝓝 (x i)] fun _ => u := by
      filter_upwards [Iio_mem_nhds ((hOrder hi).trans_lt hXL)] with z hz
      exact hL z hz.le
    rw [← iteratedDeriv_one, h.iteratedDeriv_eq 1, iteratedDeriv_one, deriv_const]
  · have h : ψ =ᶠ[𝓝 (x i)] fun _ => v := by
      filter_upwards [Ioi_mem_nhds (hXR.trans_le (hOrder hi))] with z hz
      exact hR z hz.le
    rw [← iteratedDeriv_one, h.iteratedDeriv_eq 1, iteratedDeriv_one, deriv_const]

end LevyProbe
