module

public import Gaussian.ShortRangeItoEnergyDrift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrating the dissipative square-error inequality over the smoothing interval. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory

namespace LevyProbe

/-- `universalityperturbation2`: a weighted Itô drift inequality and its
integrated noise increment bound control the dissipation. An endpoint
squared error only contributes through its initial value (LSY v4 (3.158)). -/
theorem integral_shortRangeEnergy_le_of_ito_drift {a b diffusion tolerance initial final noise : ℝ}
    (hab : a ≤ b) (hTolerance : 0 < diffusion) (hEnd : 0 ≤ final)
    {energy error drift : ℝ → ℝ} (hEnergy : IntervalIntegrable energy volume a b)
    (hError : IntervalIntegrable error volume a b) (hDrift : IntervalIntegrable drift volume a b)
    (hInequality : ∀ t ∈ Icc a b, drift t ≤ -diffusion * energy t + error t)
    (hIdentity : final - initial = (∫ t in a..b, drift t) + noise)
    (hNoise : |noise| ≤ tolerance) :
    (∫ t in a..b, energy t) ≤ (initial + (∫ t in a..b, error t) + tolerance) / diffusion := by
  have h := intervalIntegral.integral_mono_on hab hDrift ((hEnergy.const_mul (-diffusion)).add hError)
    hInequality
  rw [intervalIntegral.integral_add (hEnergy.const_mul _) hError, intervalIntegral.integral_const_mul] at h
  apply (le_div_iff₀ hTolerance).mpr
  have hNoise' := (le_abs_self noise).trans hNoise
  nlinarith only [h, hEnd, hIdentity, hNoise']

/-- `universalityperturbation2`: a pointwise error controlled by local
Dirichlet energy and a mean-error envelope has the corresponding
quadratic time-average estimate (LSY v4 (3.169)–(3.173)). -/
theorem integral_shortRangeAveragedErrorSq_le {a b scale meanError energyBound : ℝ} (hab : a < b)
    (hScale : 0 ≤ scale) {f energy : ℝ → ℝ} (hF : IntervalIntegrable (fun t => (f t)^2) volume a b)
    (hEnergy : IntervalIntegrable energy volume a b)
    (hPoint : ∀ t ∈ Icc a b, (f t)^2 ≤ scale * energy t + meanError)
    (hInt : (∫ t in a..b, energy t) ≤ energyBound) :
    (∫ t in a..b, (f t)^2) / (b - a) ≤ scale * energyBound / (b - a) + meanError := by
  have h := intervalIntegral.integral_mono_on hab.le hF
    ((hEnergy.const_mul scale).add (continuous_const.intervalIntegrable _ _)) hPoint
  rw [intervalIntegral.integral_add (hEnergy.const_mul _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  rw [add_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
  have hScaled := mul_le_mul_of_nonneg_left hInt hScale
  nlinarith only [h, hScaled]

end LevyProbe
