module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Explicit integration of the inverse powers in the loop error envelope. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

theorem integral_inv_height_sq_of_pos {r H : ℝ} (hr : 0 < r) (hH : 0 < H) :
    (∫ y in r..H, y⁻¹^2) = r⁻¹ - H⁻¹ := by
  have hZ := integral_zpow (a := r) (b := H) (n := -2)
    (Or.inr ⟨by norm_num, notMem_uIcc_of_lt hr hH⟩)
  have hEq (y : ℝ) : y ^ (-2 : ℤ) = y⁻¹^2 := by simp only [zpow_neg, zpow_ofNat, inv_pow]
  simp_rw [hEq] at hZ
  norm_num at hZ
  simpa only [inv_pow, div_neg, div_one, neg_sub] using hZ

/-- Integrating the core envelope over the strip and adding the bottom
boundary costs one inverse small height and one logarithm. -/
theorem integral_abs_cutoff_mul_inverseHeightEnvelope_le
    {r H U V : ℝ} (hr : 0 < r) (hrH : r ≤ H) (hU : 0 ≤ U) (hV : 0 ≤ V)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ' : ∀ y ∈ Icc r H, |χ y| ≤ 1) :
    (∫ y in r..H, |χ y| * (U*y⁻¹^2+V*y⁻¹)) +
        |r*χ r| * (U*r⁻¹^2+V*r⁻¹) ≤ 2*U*r⁻¹ + V*(1+Real.log (H/r)) := by
  have hHeight (y : ℝ) (hy : y ∈ [[r,H]]) : 0 < y := by
    rw [uIcc_of_le hrH] at hy
    exact hr.trans_le hy.1
  have hC : ContinuousOn (fun y : ℝ => y⁻¹) [[r,H]] :=
    continuousOn_id.inv₀ fun y hy => (hHeight y hy).ne'
  have hE : ContinuousOn (fun y : ℝ => U*y⁻¹^2+V*y⁻¹) [[r,H]] :=
    (continuousOn_const.mul (hC.pow 2)).add (continuousOn_const.mul hC)
  have hCore : (∫ y in r..H, |χ y| * (U*y⁻¹^2+V*y⁻¹)) ≤
      U*(r⁻¹ - H⁻¹) + V*Real.log (H/r) := by
    calc
      _ ≤ ∫ y in r..H, U*y⁻¹^2+V*y⁻¹ :=
        intervalIntegral.integral_mono_on hrH (hχ.abs.continuousOn.mul hE).intervalIntegrable
          hE.intervalIntegrable fun y hy => by
            apply mul_le_of_le_one_left _ (hχ' y hy)
            have hy₀ : 0 ≤ y := (hr.trans_le hy.1).le
            positivity
      _ = _ := by
        have hPow : IntervalIntegrable (fun y : ℝ => y⁻¹^2) volume r H :=
          (hC.pow 2).intervalIntegrable
        have hInv : IntervalIntegrable (fun y : ℝ => y⁻¹) volume r H := hC.intervalIntegrable
        rw [intervalIntegral.integral_add (hPow.const_mul _) (hInv.const_mul _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, integral_inv_height_sq_of_pos hr (hr.trans_le hrH),
          integral_inv_of_pos hr (hr.trans_le hrH)]
  have hBoundary : |r*χ r| * (U*r⁻¹^2+V*r⁻¹) ≤ U*r⁻¹+V := by
    rw [abs_mul, abs_of_pos hr]
    refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr.le (hχ' r ⟨le_rfl, hrH⟩))
      (by positivity)).trans_eq ?_
    field_simp [hr.ne']
  have hS : 0 ≤ U*H⁻¹ := mul_nonneg hU (inv_nonneg.mpr (hr.trans_le hrH).le)
  linarith only [hCore, hBoundary, hS]

end LevyProbe
