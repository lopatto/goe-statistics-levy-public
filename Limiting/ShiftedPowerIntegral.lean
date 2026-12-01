module

public import Limiting.AngularWeightedGraph
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Uniform integrability of the shifted singularity used in the beta averaging estimates. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Real

namespace LevyProbe

theorem intervalIntegrable_shiftedAbs_neg_rpow {r : ℝ} (hr : r < 1) (c a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => |t - c| ^ (-r)) volume a b := by
  let F (t : ℝ) := |t| ^ (-r)
  have hEven (t : ℝ) : F t = F (-t) := by simp [F]
  have hPos (t : ℝ) (ht : 0 < t) : IntervalIntegrable F volume 0 t := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := t) (r := -r) (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le] at h ⊢
    apply h.congr_fun _ measurableSet_Ioc
    intro x hx
    change x ^ (-r) = |x| ^ (-r)
    rw [abs_of_pos hx.1]
  have h := (intervalIntegrable_of_even hEven hPos (a := a - c) (b := b - c)).comp_sub_right c
  simpa only [sub_add_cancel, F] using h

private theorem integral_shiftedAbs_neg_rpow_right {r c b : ℝ} (hr : r < 1) (hcb : c ≤ b) :
    (∫ t in c..b, |t - c| ^ (-r)) = (b - c) ^ (1 - r) / (1 - r) := by
  rw [intervalIntegral.integral_comp_sub_right (f := fun t : ℝ => |t| ^ (-r)) c, sub_self]
  have h := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := b - c)
    (f := fun t : ℝ => |t| ^ (-r)) (g := fun t : ℝ => t ^ (-r)) ?_
  · rw [h, integral_rpow (Or.inl (by linarith)), show -r + 1 = 1 - r by ring, Real.zero_rpow (by linarith), sub_zero]
  · intro x hx
    rw [uIcc_of_le (sub_nonneg.mpr hcb)] at hx
    change |x| ^ (-r) = x ^ (-r)
    rw [abs_of_nonneg hx.1]

private theorem integral_shiftedAbs_neg_rpow_left {r a c : ℝ} (hr : r < 1) (hac : a ≤ c) :
    (∫ t in a..c, |t - c| ^ (-r)) = (c - a) ^ (1 - r) / (1 - r) := by
  calc
    _ = ∫ t in a..c, (c - t) ^ (-r) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hac] at ht
      dsimp only
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_left (f := fun t : ℝ => t ^ (-r)) c,
        sub_self, integral_rpow (Or.inl (by linarith)),
        show -r + 1 = 1 - r by ring, Real.zero_rpow (by linarith), sub_zero]

/-- A shifted power singularity has a uniform bound at every center and interval. -/
theorem integral_shiftedAbs_neg_rpow_le {r a b : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hab : a ≤ b) (c : ℝ) : (∫ t in a..b, |t - c| ^ (-r)) ≤ 2 * (b - a) ^ (1 - r) / (1 - r) := by
  have H (x y : ℝ) := intervalIntegrable_shiftedAbs_neg_rpow hr₁ c x y
  have hA : (b - a) ^ (1 - r) / (1 - r) ≤ 2 * (b - a) ^ (1 - r) / (1 - r) :=
    div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg (sub_nonneg.mpr hab) (1 - r)]) (by linarith)
  by_cases hca : c ≤ a
  · have hC := intervalIntegrable_shiftedAbs_neg_rpow hr₁ a a b
    have h := (intervalIntegral.integral_mono_on_of_le_Ioo (a := a) (b := b) hab (H a b) hC
      (fun t ht => ?_))
    · rw [integral_shiftedAbs_neg_rpow_right hr₁ hab] at h
      exact h.trans hA
    · have h₁ : 0 < t - a := sub_pos.mpr ht.1
      have h₂ : 0 ≤ t - c := sub_nonneg.mpr (hca.trans ht.1.le)
      simp only [abs_of_nonneg h₁.le, abs_of_nonneg h₂]
      exact Real.rpow_le_rpow_of_nonpos h₁ (by linarith) (neg_nonpos.mpr hr.le)
  by_cases hbc : b ≤ c
  · have hC := intervalIntegrable_shiftedAbs_neg_rpow hr₁ b a b
    have h := intervalIntegral.integral_mono_on_of_le_Ioo (a := a) (b := b) hab (H a b) hC (fun t ht => ?_)
    · rw [integral_shiftedAbs_neg_rpow_left hr₁ hab] at h
      exact h.trans hA
    · have h₁ : 0 < b - t := sub_pos.mpr ht.2
      have h₂ : t - c ≤ 0 := sub_nonpos.mpr (ht.2.le.trans hbc)
      simp only [abs_of_nonpos (sub_nonpos.mpr ht.2.le), abs_of_nonpos h₂, neg_sub]
      exact Real.rpow_le_rpow_of_nonpos h₁ (by linarith) (neg_nonpos.mpr hr.le)
  have hac : a ≤ c := le_of_lt (lt_of_not_ge hca)
  have hcb : c ≤ b := le_of_lt (lt_of_not_ge hbc)
  rw [← intervalIntegral.integral_add_adjacent_intervals (H a c) (H c b),
    integral_shiftedAbs_neg_rpow_left hr₁ hac, integral_shiftedAbs_neg_rpow_right hr₁ hcb]
  have hL := Real.rpow_le_rpow (sub_nonneg.mpr hac) (by linarith : c - a ≤ b - a) (by linarith : 0 ≤ 1 - r)
  have hR := Real.rpow_le_rpow (sub_nonneg.mpr hcb) (by linarith : b - c ≤ b - a) (by linarith : 0 ≤ 1 - r)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem abs_affine_rpow {r c d t : ℝ} (hd : d ≠ 0) :
    |c + d * t| ^ r = |d| ^ r * |t - (-c / d)| ^ r := by
  have h : c + d * t = d * (t - (-c / d)) := by field_simp [hd]; ring
  rw [h, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

/-- Uniform affine singularity bound, with the exact slope dependence. -/
theorem integral_abs_affine_neg_rpow_le {r a b c d : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hab : a ≤ b) (hd : d ≠ 0) :
    (∫ t in a..b, |c + d * t| ^ (-r)) ≤ |d| ^ (-r) * (2 * (b - a) ^ (1 - r) / (1 - r)) := by
  simp_rw [abs_affine_rpow hd]
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_shiftedAbs_neg_rpow_le hr hr₁ hab (-c / d)) (Real.rpow_nonneg (abs_nonneg _) _)

theorem intervalIntegrable_abs_affine_neg_rpow {r : ℝ} (hr : r < 1) (a b c : ℝ) {d : ℝ}
    (hd : d ≠ 0) : IntervalIntegrable (fun t => |c + d * t| ^ (-r)) volume a b := by
  simp_rw [abs_affine_rpow hd]
  exact (intervalIntegrable_shiftedAbs_neg_rpow hr (-c / d) a b).const_mul _

end LevyProbe
