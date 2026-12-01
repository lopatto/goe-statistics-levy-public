module

public import Gaussian.DeformedShiftOuterCutoff
public import Gaussian.ShiftDeletionHeightIntegrals

/-! The almost-analytic cutoff derivative has fixed L¹ mass and lives
at large spectral height. This gives the source's high-cutoff error. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Interval Topology

namespace LevyProbe

/-- A positive-height part of the scaled cutoff derivative charges the
Ward envelope only at the cutoff radius or higher. -/
theorem intervalIntegral_abs_deriv_scaledShiftCutoff_ward_le
    {C R r H : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (hr : 0 < r) (hrH : r ≤ H) :
    (∫ y in r..H, |deriv (scaledShiftCutoff R) y| * Real.sqrt (C/y^3)) ≤
      (∫ y, |deriv unitShiftBump y|)*Real.sqrt (C/R^3) := by
  let χ := scaledShiftCutoff R
  let A (y : ℝ) := Real.sqrt (C/y^3)
  let L := Real.sqrt (C/R^3)
  have hχ := contDiff_scaledShiftCutoff R
  have hd : Continuous (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2.continuous
  have hA : ContinuousOn A [[r,H]] := by
    apply Real.continuous_sqrt.comp_continuousOn
    exact continuousOn_const.div (continuousOn_id.pow 3) (fun y hy => by
      rw [uIcc_of_le hrH] at hy
      exact (pow_pos (hr.trans_le hy.1) 3).ne')
  have hCut (y : ℝ) (hy : y ∈ Icc r H) (hdy : deriv χ y ≠ 0) : R ≤ y := by
    by_contra! h
    have hY : 0 < y := hr.trans_le hy.1
    have hχY : χ =ᶠ[𝓝 y] fun _ => 1 :=
      eventuallyEq_one_scaledShiftCutoff hR (by rwa [abs_of_pos hY])
    exact hdy (hχY.deriv_eq.trans (by simp))
  have h₁ : (∫ y in r..H, |deriv χ y| *A y) ≤ (∫ y in r..H, |deriv χ y|)*L := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on hrH ((hd.abs.continuousOn.mul hA).intervalIntegrable)
      ((hd.abs.mul continuous_const).intervalIntegrable _ _) fun y hy => ?_
    by_cases hdy : deriv χ y = 0
    · simp [hdy]
    · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hC (pow_pos hR 3)
        (pow_le_pow_left₀ hR.le (hCut y hy hdy) 3))
  have hI : Integrable (fun y => |deriv χ y|) := hd.abs.integrable_of_hasCompactSupport
    (hasCompactSupport_scaledShiftCutoff hR).deriv.abs
  have hD : (∫ y in r..H, |deriv χ y|) ≤ ∫ y, |deriv unitShiftBump y| := by
    rw [intervalIntegral.integral_of_le hrH,← (integral_abs_derivs_scaledShiftCutoff hR).2.1]
    exact setIntegral_le_integral hI (ae_of_all _ fun _ => abs_nonneg _)
  exact h₁.trans (mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg _))

end LevyProbe
