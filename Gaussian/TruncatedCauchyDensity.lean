module

public import Gaussian.TruncatedCauchyLaw
public import Gaussian.ProbabilityCharFunDensity
import Gaussian.ProbabilityCharFunDensityOrder
import Gaussian.TruncatedCauchyFourierMoments
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The smooth Lebesgue density of the cutoff Cauchy semigroup. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the inverse characteristic transform of
the cutoff Cauchy transition. This density is with respect to Lebesgue
measure. Sampling it on the grid of spacing `1 / (N * density)` uses
that spacing as the mass factor in the discrete comparison. -/
def truncatedCauchyLebesgueDensity (time density cutoff : ℝ≥0) : ℝ → ℝ :=
  probabilityCharFunDensity (truncatedCauchyLaw time density cutoff)

private theorem norm_charFun_truncatedCauchyLaw (time density cutoff : ℝ≥0) (frequency : ℝ) :
    ‖charFun (truncatedCauchyLaw time density cutoff) frequency‖ =
      Real.exp (-(time : ℝ) * truncatedCauchySymbol density cutoff frequency) := by
  rw [charFun_truncatedCauchyLaw, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.norm_exp_ofReal]

theorem integrable_charFun_truncatedCauchyLaw {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) :
    Integrable (charFun (truncatedCauchyLaw time density cutoff : Measure ℝ)) := by
  have ht : 0 < (time : ℝ) := by exact_mod_cast hTime
  have hρ : 0 < (density : ℝ) := by exact_mod_cast hDensity
  have hη : 0 < (cutoff : ℝ) := by exact_mod_cast hCutoff
  refine (integrable_norm_iff (continuous_charFun.aestronglyMeasurable)).mp ?_
  simpa only [pow_zero, one_mul, norm_charFun_truncatedCauchyLaw] using
    integrable_abs_pow_mul_truncatedCauchyExp ht hρ hη 0

/-- `universalityperturbation2`: the cutoff transition law has a nonnegative
pointwise density whose integral represents the probability measure. -/
theorem truncatedCauchyLebesgueDensity_spec {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) :
    (∀ x, 0 ≤ truncatedCauchyLebesgueDensity time density cutoff x) ∧
      (truncatedCauchyLaw time density cutoff : Measure ℝ) =
        volume.withDensity (fun x => ENNReal.ofReal (truncatedCauchyLebesgueDensity time density cutoff x)) :=
  probabilityCharFunDensity_spec (integrable_charFun_truncatedCauchyLaw hTime hDensity hCutoff)

/-- `universalityperturbation2`: the cutoff transition density has every
spatial derivative at positive time. -/
theorem contDiff_truncatedCauchyLebesgueDensity {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (truncatedCauchyLebesgueDensity time density cutoff) := by
  have ht : 0 < (time : ℝ) := by exact_mod_cast hTime
  have hρ : 0 < (density : ℝ) := by exact_mod_cast hDensity
  have hη : 0 < (cutoff : ℝ) := by exact_mod_cast hCutoff
  apply contDiff_probabilityCharFunDensity
  intro k _
  have hScale : 0 < 2 * Real.pi := by positivity
  have hUnscaled := integrable_abs_pow_mul_truncatedCauchyExp ht hρ hη k
  have hScaled := hUnscaled.comp_mul_left' hScale.ne'
  have hWeighted := hScaled.const_mul ((2 * Real.pi) ^ k)⁻¹
  apply hWeighted.congr (Eventually.of_forall fun ξ => ?_)
  change ((2 * Real.pi)^k)⁻¹ * (|2 * Real.pi * ξ|^k *
    Real.exp (-(time : ℝ) * truncatedCauchySymbol density cutoff (2 * Real.pi * ξ))) = _
  rw [Real.norm_eq_abs, norm_charFun_truncatedCauchyLaw, abs_mul, abs_of_nonneg hScale.le,
    mul_pow (2 * Real.pi) |ξ|]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hScale.ne'), one_mul]

theorem truncatedCauchyLebesgueDensity_mass {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) :
    Integrable (truncatedCauchyLebesgueDensity time density cutoff) ∧
      (∫ x, truncatedCauchyLebesgueDensity time density cutoff x) = 1 :=
  probabilityCharFunDensity_mass (integrable_charFun_truncatedCauchyLaw hTime hDensity hCutoff)

end LevyProbe
