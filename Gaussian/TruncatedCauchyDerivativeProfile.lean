module

public import Gaussian.TruncatedCauchyDensity
public import Gaussian.CauchyTailJumpLaw
import Gaussian.CauchyInverseCompoundPoisson

/-! The sharp spatial derivative envelope for the cutoff Cauchy density. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace LevyProbe

/-- `universalityperturbation2`: all spatial derivatives of the cutoff
transition are controlled by the full Cauchy profile at the same time.
For `time ≤ cutoff`, the exponential prefactor is bounded in terms of
the density alone (LSY v4 (3.96)). -/
theorem abs_iteratedDeriv_truncatedCauchyLebesgueDensity_le {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (k : ℕ) (x : ℝ) :
    let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    |iteratedDeriv k (truncatedCauchyLebesgueDensity time density cutoff) x| ≤
      3 * Real.exp (u * (Real.pi + 1)) * ((k.factorial : ℝ) / (γ : ℝ)^k) * cauchyPDFReal 0 γ x := by
  let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
  let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
  let rate := cauchyTailJumpIntensity time density cutoff
  let K : ℝ≥0 := Real.toNNReal Real.pi
  let μ : Measure ℝ := truncatedCauchyLaw time density cutoff
  let jump := cauchyTailJumpMeasure (cutoff : ℝ)
  have hη : 0 < (cutoff : ℝ) := by exact_mod_cast hCutoff
  have hρ : 0 < (density : ℝ) := by exact_mod_cast hDensity
  have ht : 0 < (time : ℝ) := by exact_mod_cast hTime
  have hγReal : (γ : ℝ) = Real.pi * (density : ℝ) * (time : ℝ) :=
    Real.coe_toNNReal _ (by positivity)
  have hγPos : 0 < γ := by
    apply NNReal.coe_lt_coe.mp
    rw [NNReal.coe_zero, hγReal]
    positivity
  have hRateReal : (rate : ℝ) = u := Real.coe_toNNReal u (by dsimp [u]; positivity)
  have hKReal : (K : ℝ) = Real.pi := Real.coe_toNNReal _ Real.pi_pos.le
  let _ := cauchyTailJumpMeasure_probability hη
  have hConv : μ ∗ realCompoundPoissonMeasure rate jump = cauchyMeasure 0 γ := by
    rw [Measure.conv_comm]
    exact cauchyTailCompoundPoisson_conv_truncatedCauchyLaw time density hCutoff
  have hJump : jump ≤ K • cauchyMeasure 0 cutoff := by
    have h := cauchyTailJumpMeasure_le_cauchyMeasure hη
    change jump ≤ ENNReal.ofReal Real.pi • cauchyMeasure 0 cutoff
    simpa only [jump, Real.toNNReal_coe] using h
  have hRatio : 1 + (rate : ℝ) * (K : ℝ) * ((cutoff : ℝ) / (γ : ℝ)) = 3 := by
    rw [hRateReal, hKReal, hγReal]
    dsimp [u]
    field_simp [Real.pi_pos.ne', hη.ne', ht.ne', hρ.ne']
    ring
  have h := abs_iteratedDeriv_probabilityCharFunDensity_le_of_conv hγPos hConv hJump k x
  change |iteratedDeriv k (probabilityCharFunDensity μ) x| ≤ _
  rw [hRatio, hRateReal, hKReal, mul_comm (Real.exp _)] at h
  exact h

end LevyProbe
