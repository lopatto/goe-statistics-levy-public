module

public import Limiting.AngularBetaSingularity

/-! The three scalar radial regions for the beta transition's negative moment. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Interval

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

/-- The signed centered coordinate of a beta transition. -/
def centeredBetaArgument (c R v : ℝ) : ℝ := R * (2 * v - 1) + (1 - R) * c

/-- For small radius the initial signed center dominates the possible angular increment. -/
theorem centeredBetaArgument_abs_ge_small {c R v : ℝ} (hc : |c| ≤ 1) (hR : 0 ≤ R)
    (hSmall : R ≤ |c| / 4) (hv : v ∈ Icc 0 1) : |c| / 2 ≤ |centeredBetaArgument c R v| := by
  have hY : |2 * v - 1| ≤ 1 := abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hRc : 0 ≤ 1 - R := by linarith
  have h := abs_sub_abs_le_abs_sub ((1 - R) * c) (-(R * (2 * v - 1)))
  rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hRc, abs_of_nonneg hR, sub_neg_eq_add, add_comm] at h
  have hδR := mul_le_of_le_one_right hR hc
  have hvR := mul_le_of_le_one_right hR hY
  unfold centeredBetaArgument
  linarith

/-- For large radius the singular center is in the middle half of the v interval. -/
theorem integrableOn_betaWeight_mul_centeredBetaArgument {β r c R : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) (hR : 0 < R) (hc : |(1 - R) * c| ≤ R / 2) :
    IntegrableOn (fun v => angularBetaWeight β β v * |centeredBetaArgument c R v| ^ (-r)) (Ioo 0 1) ∧
    (∫ v in Ioo (0 : ℝ) 1, angularBetaWeight β β v * |centeredBetaArgument c R v| ^ (-r)) ≤
      (2 * R) ^ (-r) * (((1 / 8 : ℝ) ^ (β - 1)) ^ 2 * (2 / (1 - r)) +
        (1 / 8 : ℝ) ^ (-r) * ∫ v in Ioo (0 : ℝ) 1, angularBetaWeight β β v) := by
  let x := (R - (1 - R) * c) / (2 * R)
  have h₂R : 0 < 2 * R := by positivity
  have hx : x ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
    obtain ⟨hL, hU⟩ := abs_le.mp hc
    refine ⟨(le_div_iff₀ h₂R).mpr ?_, (div_le_iff₀ h₂R).mpr ?_⟩ <;> linarith
  have hEq (v : ℝ) : |centeredBetaArgument c R v| ^ (-r) = (2 * R) ^ (-r) * |v - x| ^ (-r) := by
    have h : centeredBetaArgument c R v = (2 * R) * (v - x) := by
      unfold centeredBetaArgument x
      field_simp [hR.ne']
      ring
    rw [h, abs_mul, abs_of_pos h₂R, Real.mul_rpow h₂R.le (abs_nonneg _)]
  have hF : (fun v => angularBetaWeight β β v * |centeredBetaArgument c R v| ^ (-r)) =
      fun v => (2 * R) ^ (-r) * (angularBetaWeight β β v * |v - x| ^ (-r)) := by
    funext v
    rw [hEq]
    ring
  rw [hF, integral_const_mul]
  obtain ⟨hI, hB⟩ := integrableOn_betaWeight_mul_shiftedAbs_neg_rpow hβ hβ₁ hr hr₁ hx
  exact ⟨hI.const_mul _, mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg h₂R.le _)⟩

/-- At comparable radii, integrate in the radial variable where the slope is large. -/
theorem integral_centeredBetaArgument_comparable_le {r c v : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hc₀ : 0 < |c|) (hc₁ : |c| ≤ 1) :
    let a := |c| / 4
    let b := min (4 * |c|) (3 / 4)
    let C := 4 * (2 : ℝ) ^ r + (1 / 8 : ℝ) ^ (-r) * (2 * (4 : ℝ) ^ (1 - r) / (1 - r))
    IntervalIntegrable (fun R => |centeredBetaArgument c R v| ^ (-r)) volume a b ∧
      (∫ R in a..b, |centeredBetaArgument c R v| ^ (-r)) ≤ C * |c| ^ (1 - r) := by
  dsimp only
  let a := |c| / 4
  let b := min (4 * |c|) (3 / 4)
  let C₁ := 4 * (2 : ℝ) ^ r
  let C₂ := (1 / 8 : ℝ) ^ (-r) * (2 * (4 : ℝ) ^ (1 - r) / (1 - r))
  let d := 2 * v - 1 - c
  let f (R : ℝ) := |centeredBetaArgument c R v| ^ (-r)
  have ha : 0 ≤ a := by unfold a; positivity
  have hab : a ≤ b := by
    unfold a b
    exact le_min (by linarith) (by linarith)
  have hW : b - a ≤ 4 * |c| := by linarith [min_le_left (4 * |c|) (3 / 4)]
  have hB : b ≤ 4 * |c| := min_le_left _ _
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  have hC₂ : 0 ≤ C₂ := by unfold C₂; positivity
  have hW₀ : 0 ≤ |c| ^ (1 - r) := Real.rpow_nonneg (abs_nonneg _) _
  have hAffine (R : ℝ) : centeredBetaArgument c R v = c + d * R := by
    unfold centeredBetaArgument d
    ring
  by_cases hSmall : |d| ≤ 1 / 8
  · let U := (|c| / 2) ^ (-r)
    have hBnd (R : ℝ) (hR : R ∈ Icc a b) : f R ≤ U := by
      have hR₂ : 0 ≤ R := ha.trans hR.1
      have h := abs_sub_abs_le_abs_sub c (-(d * R))
      rw [abs_neg, abs_mul, abs_of_nonneg hR₂, sub_neg_eq_add] at h
      have hD := mul_le_mul_of_nonneg_right hSmall hR₂
      have hR₁ := hR.2.trans hB
      have hL : |c| / 2 ≤ |c + d * R| := by linarith
      unfold f U
      rw [hAffine]
      exact Real.rpow_le_rpow_of_nonpos (half_pos hc₀) hL (neg_nonpos.mpr hr.le)
    have hM : Measurable f := by unfold f centeredBetaArgument; fun_prop
    have hI : IntervalIntegrable f volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      have hU : IntegrableOn (fun _ : ℝ => U) (Ioc a b) :=
        integrableOn_const (measure_Ioc_lt_top (a := a) (b := b)).ne
      refine hU.mono' hM.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with R hR
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hBnd R (Ioc_subset_Icc_self hR)
    have hBound := intervalIntegral.integral_mono_on hab hI (intervalIntegrable_const (c := U)) hBnd
    rw [intervalIntegral.integral_const, smul_eq_mul] at hBound
    refine ⟨hI, hBound.trans ?_⟩
    change (b - a) * U ≤ (C₁ + C₂) * _
    have hC : (4 * |c|) * U = C₁ * |c| ^ (1 - r) := by
      unfold U C₁
      rw [Real.div_rpow (abs_nonneg _) (by norm_num : 0 ≤ (2 : ℝ)),
        Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), div_inv_eq_mul]
      calc
        _ = 4 * (2 : ℝ) ^ r * (|c| ^ (1 : ℝ) * |c| ^ (-r)) := by rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add hc₀, sub_eq_add_neg]
    calc
      _ ≤ (4 * |c|) * U := mul_le_mul_of_nonneg_right hW (Real.rpow_nonneg (by positivity) _)
      _ = _ := hC
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂) hW₀
  · have hD : 0 < |d| := (by norm_num : (0 : ℝ) < 1 / 8).trans (lt_of_not_ge hSmall)
    have hd : d ≠ 0 := abs_pos.mp hD
    have hI : IntervalIntegrable f volume a b := by
      simpa only [f, hAffine] using (intervalIntegrable_abs_affine_neg_rpow hr₁ a b c hd)
    have h' := integral_abs_affine_neg_rpow_le hr hr₁ hab (c := c) hd
    have hBound : (∫ R in a..b, f R) ≤ |d| ^ (-r) * (2 * (b - a) ^ (1 - r) / (1 - r)) := by
      simpa only [f, hAffine] using h'
    refine ⟨hI, hBound.trans ?_⟩
    have hP := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 8) (le_of_not_ge hSmall)
      (neg_nonpos.mpr hr.le)
    have hQ := Real.rpow_le_rpow (sub_nonneg.mpr hab) hW (by linarith : 0 ≤ 1 - r)
    have hCap : |d| ^ (-r) * (2 * (b - a) ^ (1 - r) / (1 - r)) ≤ C₂ * |c| ^ (1 - r) := by
      calc
        _ ≤ (1 / 8 : ℝ) ^ (-r) * (2 * (4 * |c|) ^ (1 - r) / (1 - r)) :=
          mul_le_mul hP (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by norm_num))
            (by linarith)) (by positivity) (by positivity)
        _ = _ := by unfold C₂; rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (abs_nonneg _)]; ring
    exact hCap.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) hW₀)

end LevyProbe
