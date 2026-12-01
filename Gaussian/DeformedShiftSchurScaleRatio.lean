module

public import Gaussian.DeformedShiftNativeSchurMoments
public import Gaussian.SchurFluctuationAveragingHighMomentTail

/-! The centered denominator scale is small against the full expected
denominator throughout the native spectral strip. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The two fluctuation scales combine without weakening the factor
`(n*a)^{-1/2}` after dividing by the full height-plus-time floor. -/
theorem deformedShiftSchurScale_mul_sqrt_le
    {n t a : ℝ} (hn : 0 < n) (ht : 0 ≤ t) (ha : 0 < a) :
    deformedShiftSchurScale n t a*Real.sqrt (n*a) ≤ 2*(a+t) := by
  have hw := Real.sqrt_pos.2 (mul_pos hn ha)
  have hs : Real.sqrt (t/n)*Real.sqrt (n*a) = Real.sqrt (t*a) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hta : Real.sqrt (t*a) ≤ a+t := by
    refine (Real.sqrt_le_sqrt (show t*a ≤ (a+t)^2 by
      nlinarith only [sq_nonneg a,sq_nonneg t,mul_nonneg ha.le ht])).trans_eq ?_
    rw [Real.sqrt_sq (add_nonneg ha.le ht)]
  unfold deformedShiftSchurScale
  rw [add_mul,div_mul_cancel₀ _ hw.ne',hs]
  linarith only [hta,ha]

/-- Moment-to-tail transfer for the actual centered denominator, at every
positive threshold and nonreal height. -/
theorem measureReal_norm_centered_deformedShiftSchurDenominator_gt_le_moment
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0)
    {k : ℕ} (hk : 0 < k) {d : ℝ} (hd : 0 < d) :
    let μ := gaussianFrom u t
    let D (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im-
      (∫ v, deformedShiftSchurDenominator v i z.re z.im ∂μ)
    μ.real {w | d < ‖D w‖} ≤ (∫ w, ‖D w‖^k ∂μ)/d^k := by
  intro μ D
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hD : MemLp D k μ :=
    (memLp_deformedShiftSchurDenominator_nat_of_ne u hu i ht hz hk).sub (memLp_const _)
  exact measureReal_norm_gt_le_powMoment_div hD.integrable_norm_pow' hd

end LevyProbe
