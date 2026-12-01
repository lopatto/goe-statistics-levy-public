module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Failure probability for the common Borel rank and endpoint event. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped ENNReal

namespace LevyProbe

/-- The common path event and the `N^2` averaged rank sections
remain at arbitrary inverse-power probability. The factor two is
the fixed auxiliary-start selection loss. -/
theorem shortRange_homogenization_failure_budget {n : ℕ} (hn : 2 ≤ n) (D : ℝ) :
    let N := (n:ℝ)
    let p := ENNReal.ofReal (N^(-(D+4)))
    p+(n:ℝ≥0∞)^2*(p+p/(2:ℝ≥0∞)⁻¹) ≤ ENNReal.ofReal (N^(-D)) := by
  intro N p
  have hN : 2 ≤ N := by unfold N; exact_mod_cast hn
  have hN₀ : 0 < N := (by norm_num : (0:ℝ) < 2).trans_le hN
  let q := N^(-(D+4))
  have hq : 0 ≤ q := Real.rpow_nonneg hN₀.le _
  change ENNReal.ofReal q+(n:ℝ≥0∞)^2*(ENNReal.ofReal q+ENNReal.ofReal q/(2:ℝ≥0∞)⁻¹) ≤ _
  have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hn₂ : (n:ℝ≥0∞)^2 = ENNReal.ofReal (N^2) := by
    rw [ENNReal.ofReal_pow hN₀.le,show ENNReal.ofReal N = (n:ℝ≥0∞) from ENNReal.ofReal_natCast n]
  rw [div_eq_mul_inv,inv_inv,h2,hn₂,← ENNReal.ofReal_mul hq,
    ← ENNReal.ofReal_add hq (by positivity : 0 ≤ q*2),
    ← ENNReal.ofReal_mul (sq_nonneg N),← ENNReal.ofReal_add hq (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hN₂ : (4:ℝ) ≤ N^2 := by
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hN 2
  have hCoeff : 1+3*N^2 ≤ N^4 := by
    have h := mul_le_mul_of_nonneg_right hN₂ (sq_nonneg N)
    nlinarith only [h,hN₂]
  calc
    _ = (1+3*N^2)*q := by ring
    _ ≤ N^4*q := mul_le_mul_of_nonneg_right hCoeff hq
    _ = _ := by
      unfold q
      rw [← Real.rpow_natCast N 4,← Real.rpow_add hN₀]
      congr 1
      norm_num

end LevyProbe
