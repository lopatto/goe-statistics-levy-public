module

public import Gaussian.CauchyGridMass
public import Gaussian.ShortRangeBlockMassTail
public import Gaussian.ShortRangeCauchyProfileBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Time-independent summable bounds on the last short kernel segment. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- The index Cauchy majorant `constant * width / (width^2 + |center - i|^2)`. -/
def shortRangeIndexCauchyEnvelope {n : ℕ} (center : Fin n) (width constant : ℝ) (i : Fin n) : ℝ :=
  constant * width / (width^2 + (Nat.dist center.val i.val : ℝ)^2)

/-- The common pointwise envelope has bounded counting mass without
multiplying its peak by the full number of ranks. -/
theorem sum_shortRangeIndexCauchyEnvelope_le {n : ℕ} (center : Fin n) {width constant : ℝ}
    (hWidth : 0 < width) (hC : 0 ≤ constant) :
    (∑ i, shortRangeIndexCauchyEnvelope center width constant i) ≤
      (constant * Real.pi) * (1 + 1 / width) := by
  let γ := Real.toNNReal width
  let grid := flatParticleGrid (n := n) 0 1
  let p (i : Fin n) := cauchyPDFReal 0 γ (grid i - grid center)
  have hγ : 0 < γ := Real.toNNReal_pos.mpr hWidth
  have hP (i : Fin n) : shortRangeIndexCauchyEnvelope center width constant i = (constant * Real.pi) * p i := by
    have hd := abs_flatParticleGrid_sub 0 1 zero_le_one i center
    change |grid i - grid center| = 1 * (Nat.dist i.val center.val : ℝ) at hd
    rw [one_mul,Nat.dist_comm] at hd
    have hSq : (grid i - grid center)^2 = (Nat.dist center.val i.val : ℝ)^2 := by rw [← sq_abs,hd]
    unfold shortRangeIndexCauchyEnvelope p
    rw [cauchyPDFReal_def,sub_zero,hSq,Real.coe_toNNReal _ hWidth.le]
    field_simp [Real.pi_ne_zero,mul_ne_zero hWidth.ne' hWidth.ne',
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hWidth) (sq_nonneg (Nat.dist center.val i.val : ℝ))).ne']
    ring
  have hMass := mesh_mul_sum_cauchyPDFReal_flat_le hγ (grid center) 0
    (show 0 ≤ (1 : ℝ) by norm_num) (n := n)
  rw [Real.coe_toNNReal _ hWidth.le,one_mul] at hMass
  simp_rw [hP]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hMass (mul_nonneg hC Real.pi_pos.le)

/-- When the moved positive time is between one and two chosen widths,
one Cauchy sequence bounds every value in the last-step kernel row. -/
theorem shortRange_entry_le_indexCauchyEnvelope_on_window
    {n : ℕ} (center i : Fin n) {width span R peak tail value : ℝ}
    (hWidth : 0 < width) (hSpan₀ : width ≤ span) (hSpan₁ : span ≤ 2 * width)
    (hR : 0 ≤ R) (hPeak₀ : 0 ≤ peak) (hTail₀ : 0 ≤ tail)
    (hPeak : value ≤ peak / span)
    (hFar : R * span < (Nat.dist center.val i.val : ℝ) →
      value ≤ tail * span / (Nat.dist center.val i.val : ℝ)^2) :
    let ratio := max 1 (2 * R)
    let C := max (peak * (1 + ratio^2)) (4 * tail)
    value ≤ shortRangeIndexCauchyEnvelope center width C i := by
  intro ratio C
  let d : ℝ := Nat.dist center.val i.val
  have hPeak' := hPeak.trans (div_le_div_of_nonneg_left hPeak₀ hWidth hSpan₀)
  have hR' : R * span ≤ ratio * width := by
    have h := mul_le_mul_of_nonneg_left hSpan₁ hR
    exact h.trans ((by ring : R * (2 * width) = (2 * R) * width).trans_le
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hWidth.le))
  have hFar' : ratio * width < d → value ≤ (2 * tail) * width / d^2 := by
    intro hd
    refine (hFar (hR'.trans_lt hd)).trans ?_
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hSpan₁ hTail₀).trans_eq (by ring)) (sq_nonneg _)
  have h := le_shortRangeCauchyProfile_of_peak_far hWidth (show 0 ≤ d by positivity) (le_max_left 1 (2 * R))
    hPeak₀ (mul_nonneg (by norm_num) hTail₀) hPeak' hFar'
  have hc : max (peak * (1 + ratio^2)) (2 * (2 * tail)) = C := by
    unfold C
    rw [show 2 * (2 * tail) = 4 * tail by ring]
  rw [hc] at h
  exact h

end LevyProbe
