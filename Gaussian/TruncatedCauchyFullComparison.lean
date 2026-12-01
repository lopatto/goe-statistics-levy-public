module

public import Gaussian.TruncatedCauchyTailConvolution
public import Gaussian.CauchyFullSymbol
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Increasing the outer cutoff to the full Cauchy law and comparing their masses. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace LevyProbe

/-- `universalityperturbation2`: as the jump range grows without bound,
the law converges to the Cauchy law with scale `π * density * time`. -/
theorem tendsto_truncatedCauchyLaw_cutoff_atTop (time density : ℝ≥0)
    {cutoff : ℕ → ℝ≥0} (hCutoff : Tendsto (fun n => (cutoff n : ℝ)) atTop atTop) :
    Tendsto (fun n => truncatedCauchyLaw time density (cutoff n)) atTop
      (𝓝 ((cauchyMeasure 0 (Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ)))).toProbabilityMeasure)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro frequency
  let γ : ℝ := Real.pi * (density : ℝ) * (time : ℝ)
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hInt := (integral_one_sub_cos_div_sq frequency).1.integrableOn (s := Ioi (0 : ℝ))
  have hRaw := intervalIntegral_tendsto_integral_Ioi 0 hInt hCutoff
  rw [integral_one_sub_cos_div_sq_Ioi] at hRaw
  have hSymbol :
      Tendsto (fun n => truncatedCauchySymbol density (cutoff n) frequency) atTop
        (𝓝 ((density : ℝ) * Real.pi * |frequency|)) := by
    have hT := hRaw.const_mul (2 * (density : ℝ))
    have hEnd : 2 * (density : ℝ) * (Real.pi * |frequency| / 2) =
        (density : ℝ) * Real.pi * |frequency| := by ring
    simpa only [truncatedCauchySymbol_integral (NNReal.coe_nonneg _) _, hEnd] using hT
  have hExp : Continuous (fun r : ℝ => Complex.exp (-(time : ℝ) * r)) := by fun_prop
  have hT := hExp.continuousAt.tendsto.comp hSymbol
  have hEnd : -(time : ℝ) * ((density : ℝ) * Real.pi * |frequency|) = -γ * |frequency| := by
    dsimp [γ]
    ring
  change Tendsto (fun n => charFun (truncatedCauchyLaw time density (cutoff n)) frequency) atTop
    (𝓝 (charFun (cauchyMeasure 0 (Real.toNNReal γ)) frequency))
  rw [charFun_cauchyMeasure_zero, Real.coe_toNNReal γ hγ]
  simpa only [Function.comp_def, charFun_truncatedCauchyLaw, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, hEnd] using hT

/-- `universalityperturbation2`: the full Cauchy law dominates the cutoff
law times the probability that it has no additional jumps. -/
theorem smul_truncatedCauchyLaw_le_cauchyMeasure (time density : ℝ≥0)
    {cutoff : ℝ≥0} (hCutoff : 0 < cutoff) :
    ENNReal.ofReal (Real.exp (-(2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)))) •
      (truncatedCauchyLaw time density cutoff : Measure ℝ) ≤
      cauchyMeasure 0 (Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))) := by
  let range (n : ℕ) : ℝ≥0 := cutoff + ((n : ℝ≥0) + 1)
  let L : Measure ℝ := truncatedCauchyLaw time density cutoff
  let p := ENNReal.ofReal (Real.exp (-(2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ))))
  let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
  have hOrder (n : ℕ) : cutoff < range n := by
    dsimp [range]
    exact lt_add_of_pos_right _ (by positivity)
  have hRange : Tendsto (fun n => (range n : ℝ)) atTop atTop := by
    simp only [range, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    exact tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hWeak := tendsto_truncatedCauchyLaw_cutoff_atTop time density hRange
  have hDom (n : ℕ) : p • L ≤ (truncatedCauchyLaw time density (range n) : Measure ℝ) := by
    let q := ENNReal.ofReal (Real.exp (-(2 * (time : ℝ) * (density : ℝ) *
      ((cutoff : ℝ)⁻¹ - (range n : ℝ)⁻¹))))
    have hq : p ≤ q := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      rw [div_eq_mul_inv]
      have h := mul_nonneg
        (show 0 ≤ 2 * (time : ℝ) * (density : ℝ) by positivity)
        (show 0 ≤ (range n : ℝ)⁻¹ by positivity)
      nlinarith only [h]
    apply le_trans _ (smul_truncatedCauchyLaw_le_larger time density hCutoff (hOrder n))
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [smul_apply, smul_apply]
    exact mul_le_mul' hq le_rfl
  change p • L ≤ cauchyMeasure 0 γ
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [hA.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun hKA => iSup_le fun hK => ?_
  have hLimit := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hWeak hK.isClosed
  have hFreq : ∃ᶠ n in atTop, (p • L) K ≤ (truncatedCauchyLaw time density (range n) : Measure ℝ) K :=
    (Eventually.of_forall fun n => Measure.le_iff'.mp (hDom n) K).frequently
  exact (le_limsup_of_frequently_le hFreq).trans (hLimit.trans (measure_mono hKA))

end LevyProbe
