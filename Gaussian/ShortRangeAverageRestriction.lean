module

public import Gaussian.ShortRangeNormalizedComparison
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restricting a quadratic averaged kernel estimate to the smaller endpoint window.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory Filter

namespace LevyProbe

private theorem sq_intervalIntegral_abs_le_mul_intervalIntegral_sq {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hAbs : IntervalIntegrable (fun t => |f t|) volume a b)
    (hSq : IntervalIntegrable (fun t => (f t)^2) volume a b) :
    (∫ t in a..b, |f t|)^2 ≤ (b-a) * ∫ t in a..b, (f t)^2 := by
  let length := b-a
  let mass := ∫ t in a..b, |f t|
  let energy := ∫ t in a..b, (f t)^2
  have hLen : 0 < length := sub_pos.mpr hab
  have hExpand : (fun t => (length * |f t| - mass)^2) =
      fun t => (length^2 * (f t)^2 - (2 * length * mass) * |f t|) + mass^2 := by
    funext t
    calc
      _ = (length^2 * |f t|^2 - (2 * length * mass) * |f t|) + mass^2 := by ring
      _ = _ := by rw [sq_abs]
  have hNonneg : 0 ≤ ∫ t in a..b, (length * |f t| - mass)^2 :=
    intervalIntegral.integral_nonneg_of_forall hab.le fun t => sq_nonneg _
  rw [hExpand, intervalIntegral.integral_add
    ((hSq.const_mul (length^2)).sub (hAbs.const_mul (2 * length * mass))) intervalIntegrable_const,
    intervalIntegral.integral_sub (hSq.const_mul (length^2)) (hAbs.const_mul (2 * length * mass)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hNonneg
  change 0 ≤ length^2 * energy - (2 * length * mass) * mass + length * mass^2 at hNonneg
  have hProd : length * mass^2 ≤ length * (length * energy) := by nlinarith only [hNonneg]
  exact (mul_le_mul_iff_right₀ hLen).mp hProd

/-- `universalityperturbation2`: restriction to the shorter window in
(3.181) loses the square root of the ratio of the window lengths. -/
theorem intervalAverage_abs_le_sqrt_of_longer_intervalAverage_sq {a b c d : ℝ}
    (hca : c ≤ a) (hab : a < b) (hbd : b ≤ d) (f : ℝ → ℝ) {bound : ℝ}
    (hAbs : IntervalIntegrable (fun t => |f t|) volume a b)
    (hSq : IntervalIntegrable (fun t => (f t)^2) volume c d)
    (hBound : (∫ t in c..d, (f t)^2) / (d-c) ≤ bound) :
    (∫ t in a..b, |f t|) / (b-a) ≤ Real.sqrt (((d-c)/(b-a)) * bound) := by
  have hcd := hca.trans (hab.le.trans hbd)
  have hShort : 0 < b-a := sub_pos.mpr hab
  have hLong : 0 < d-c := sub_pos.mpr (hca.trans_lt (hab.trans_le hbd))
  have hLocal := hSq.mono (by
    rw [uIcc_of_le hab.le, uIcc_of_le hcd]
    exact Icc_subset_Icc hca hbd) le_rfl
  have hInt : (∫ t in a..b, (f t)^2) ≤ ∫ t in c..d, (f t)^2 :=
    intervalIntegral.integral_mono_interval hca hab.le hbd
      (Filter.Eventually.of_forall fun t => sq_nonneg (f t)) hSq
  have hMass := (sq_intervalIntegral_abs_le_mul_intervalIntegral_sq hab f hAbs hLocal).trans
    (mul_le_mul_of_nonneg_left (hInt.trans ((div_le_iff₀ hLong).mp hBound)) hShort.le)
  have hAbsInt : 0 ≤ ∫ t in a..b, |f t| :=
    intervalIntegral.integral_nonneg_of_forall hab.le fun t => abs_nonneg _
  have hBoundNonneg : 0 ≤ bound := (div_nonneg (intervalIntegral.integral_nonneg_of_forall hcd
    fun t => sq_nonneg (f t)) hLong.le).trans hBound
  apply (sq_le_sq₀ (div_nonneg hAbsInt hShort.le) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (mul_nonneg (div_nonneg hLong.le hShort.le) hBoundNonneg), div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hShort)).mpr
  convert hMass using 1
  field_simp [hShort.ne']

end LevyProbe
