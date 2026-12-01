module

public import Gaussian.TruncatedCauchyLabelDensity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Probability.Distributions.Cauchy

/-! L¹ and pointwise bounds for the spatial slope of the probability profile. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ContDiff NNReal

namespace LevyProbe

/-- The derivative of the normalized label profile is integrable with one
inverse power of time, and its pointwise bound has two inverse powers. -/
theorem exists_truncatedCauchyLabelDensity_deriv_L1_sup {density : ℝ≥0} (hDensity : 0 < density) :
    ∃ C > 0, ∀ (time cutoff : ℝ≥0), 0 < time → time ≤ cutoff →
      let p := truncatedCauchyLabelDensity time density cutoff
      Integrable (deriv p) ∧ (∫ x, |deriv p x|) ≤ (Real.pi*C)/(time : ℝ) ∧
        ∀ x, |deriv p x| ≤ C/(time : ℝ)^2 := by
  let a := Real.pi*(density : ℝ)^2
  let C := 3*Real.exp (2*(density : ℝ)*(Real.pi+1))*(1/a)*((a/Real.pi)*(1+(a^2)⁻¹))
  have ha : 0 < a := by dsimp only [a]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro time cutoff hTime hTimeCutoff p
  have ht : 0 < (time : ℝ) := hTime
  have hSmooth := contDiff_truncatedCauchyLabelDensity hTime hDensity (hTime.trans_le hTimeCutoff)
  have hPoint (x : ℝ) : |deriv p x| ≤ (C/(time : ℝ))*(time : ℝ)/(x^2+(time : ℝ)^2) := by
    have h := abs_iteratedDeriv_truncatedCauchyLabelDensity_le_time_profile hTime hDensity hTimeCutoff 1 x
    dsimp only at h
    simpa only [p, C, a, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, pow_one] using h
  let D := (Real.pi*C)/(time : ℝ)
  have hDom (x : ℝ) : |deriv p x| ≤ D*cauchyPDFReal 0 time x := by
    refine (hPoint x).trans_eq ?_
    rw [cauchyPDFReal_def, sub_zero]
    dsimp only [D]
    field_simp [Real.pi_ne_zero, ht.ne', (show x^2+(time : ℝ)^2 ≠ 0 by positivity)]
  have hCauchy : Integrable (fun x => D*cauchyPDFReal 0 time x) :=
    (integrable_cauchyPDFReal 0 (γ := time)).const_mul D
  have hInt : Integrable (deriv p) := hCauchy.mono'
    (hSmooth.continuous_deriv (by simp)).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hDom x)
  refine ⟨hInt, ?_, ?_⟩
  · exact (integral_mono hInt.abs hCauchy hDom).trans_eq (by
      rw [integral_const_mul, integral_cauchyPDFReal_eq_one 0 hTime.ne', mul_one])
  · intro x
    refine (hPoint x).trans ?_
    rw [div_mul_cancel₀ _ ht.ne']
    exact div_le_div_of_nonneg_left hC.le (sq_pos_of_pos ht) (le_add_of_nonneg_left (sq_nonneg x))

end LevyProbe
