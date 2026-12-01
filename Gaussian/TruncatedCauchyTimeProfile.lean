module

public import Gaussian.CauchyGeneratorEnvelope
public import Gaussian.TruncatedCauchyDerivativeProfile
import Gaussian.TruncatedCauchyProfile

/-! Pointwise control of the time derivative of the cutoff Cauchy density. -/

@[expose] public section

noncomputable section

open ProbabilityTheory
open scoped NNReal Nat

namespace LevyProbe

/-- `universalityperturbation2`: the positive-time derivative of the
cutoff heat density is bounded by the reciprocal quadratic profile.
When `time ≤ cutoff`, its prefactor is bounded solely in terms of the
density, as required in LSY v4, equation (5.35). -/
theorem abs_deriv_time_truncatedCauchyLebesgueDensity_le {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (x : ℝ) :
    let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    |deriv (fun t : ℝ => truncatedCauchyLebesgueDensity (Real.toNNReal t) density cutoff x) time| ≤
      ((density : ℝ) / Real.pi) *
        (36 * Real.exp (u*(Real.pi+1)) + (8*Real.pi+2)*Real.exp u) /
        (x^2 + (γ : ℝ)^2) := by
  let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
  let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
  let A := Real.exp u
  let B := 6 * Real.exp (u*(Real.pi+1))
  let p := truncatedCauchyLebesgueDensity time density cutoff
  have hTime' : 0 < (time : ℝ) := hTime
  have hDensity' : 0 < (density : ℝ) := hDensity
  have hγReal : (γ : ℝ) = Real.pi * (density : ℝ) * (time : ℝ) :=
    Real.coe_toNNReal _ (by positivity)
  have hγ' : 0 < (γ : ℝ) := by rw [hγReal]; positivity
  have hγ : 0 < γ := hγ'
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpSmooth : ContDiff ℝ 2 p :=
    (contDiff_truncatedCauchyLebesgueDensity hTime hDensity hCutoff).of_le (by simp)
  have hpValue (y : ℝ) : |p y| ≤ A * cauchyPDFReal 0 γ y := by
    rw [abs_of_nonneg ((truncatedCauchyLebesgueDensity_spec hTime hDensity hCutoff).1 y)]
    exact truncatedCauchyLebesgueDensity_le_cauchyPDF hTime hDensity hCutoff y
  have hpSecond (y : ℝ) : |iteratedDeriv 2 p y| ≤ (B/(γ : ℝ)^2)*cauchyPDFReal 0 γ y := by
    have h := abs_iteratedDeriv_truncatedCauchyLebesgueDensity_le hTime hDensity hCutoff 2 y
    change |iteratedDeriv 2 p y| ≤
      3*Real.exp (u*(Real.pi+1))*(((2 : ℕ).factorial : ℝ)/(γ : ℝ)^2)*cauchyPDFReal 0 γ y at h
    rw [Nat.factorial_two, Nat.cast_ofNat] at h
    convert h using 1
    dsimp [B]
    ring
  have hExact := hasDerivAt_truncatedCauchyLebesgueDensity hTime' hDensity hCutoff x
  have hEnvelope := abs_truncatedCauchySymmetricGenerator_le_cauchy hγ density cutoff hpSmooth
    hA hB hpValue hpSecond x
  rw [hExact.deriv, Real.toNNReal_coe]
  refine hEnvelope.trans_eq ?_
  change (density : ℝ) * ((6*B+(8*Real.pi+2)*A)/(γ : ℝ))*cauchyPDFReal 0 γ x =
    ((density : ℝ) / Real.pi) *
      (36 * Real.exp (u*(Real.pi+1)) + (8*Real.pi+2)*Real.exp u) / (x^2 + (γ : ℝ)^2)
  rw [cauchyPDFReal_def, sub_zero]
  dsimp only [A, B]
  field_simp [hγ'.ne', Real.pi_ne_zero]
  ring

end LevyProbe
