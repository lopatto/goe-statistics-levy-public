module

public import Gaussian.TruncatedCauchyDensity
public import Gaussian.TruncatedCauchyFullComparison
import Gaussian.ProbabilityCharFunDensityOrder
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Pointwise Cauchy domination of the cutoff transition density. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyProbe

/-- `universalityperturbation2`: the heat kernel with a cutoff is bounded
by the full Cauchy profile multiplied by the inverse no-jump probability.
This gives the small-time uniform Cauchy bound used in LSY v4 (3.94) and (5.6). -/
theorem truncatedCauchyLebesgueDensity_le_cauchyPDF {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (x : ℝ) :
    truncatedCauchyLebesgueDensity time density cutoff x ≤
      Real.exp (2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)) *
        cauchyPDFReal 0 (Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))) x := by
  let a := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
  let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
  let f := truncatedCauchyLebesgueDensity time density cutoff
  let g := cauchyPDFReal 0 γ
  have hScale : 0 < (γ : ℝ) := by
    change 0 < (Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ)) : ℝ)
    rw [Real.coe_toNNReal _ (by positivity)]
    positivity
  have hScaleNe : γ ≠ 0 := by exact_mod_cast hScale.ne'
  have hf : Continuous f := (contDiff_truncatedCauchyLebesgueDensity hTime hDensity hCutoff).continuous
  have hContinuousDenom : Continuous (fun y : ℝ => (y - 0)^2 + (γ : ℝ)^2) := by fun_prop
  have hg : Continuous g := by
    unfold g cauchyPDFReal
    exact (hContinuousDenom.inv₀ fun y => by positivity).const_mul _
  have hgNonneg (y : ℝ) : 0 ≤ g y := (cauchyPDF_pos 0 hScaleNe y).le
  have hMeasure := smul_truncatedCauchyLaw_le_cauchyMeasure time density hCutoff
  rw [(truncatedCauchyLebesgueDensity_spec hTime hDensity hCutoff).2,
    cauchyMeasure_of_scale_ne_zero 0 hScaleNe] at hMeasure
  change ENNReal.ofReal (Real.exp (-a)) • (volume : Measure ℝ).withDensity
    (fun y => ENNReal.ofReal (f y)) ≤ volume.withDensity (cauchyPDF 0 γ) at hMeasure
  have hfMeas : Measurable (fun y => ENNReal.ofReal (f y)) :=
    ENNReal.measurable_ofReal.comp hf.measurable
  rw [← withDensity_smul _ hfMeas] at hMeasure
  have hSmul : ENNReal.ofReal (Real.exp (-a)) • (fun y => ENNReal.ofReal (f y)) =
      fun y => ENNReal.ofReal (Real.exp (-a) * f y) := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hAligned : (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (Real.exp (-a) * f y)) ≤
      volume.withDensity (fun y => ENNReal.ofReal (g y)) := by
    change volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-a) * f y)) ≤
      volume.withDensity (cauchyPDF 0 γ)
    rw [← hSmul]
    exact hMeasure
  have hPoint := continuous_le_of_withDensity_le (hf.const_mul (Real.exp (-a))) hg hgNonneg hAligned x
  change f x ≤ Real.exp a * g x
  calc
    _ = Real.exp a * (Real.exp (-a) * f x) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hPoint (Real.exp_nonneg _)

end LevyProbe
