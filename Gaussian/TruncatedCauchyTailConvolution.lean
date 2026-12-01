module

public import Gaussian.TruncatedCauchyLaw

/-! Comparing nested cutoffs by reinstating the omitted finite jumps. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the jumps between two positive cutoffs
form an independent compound-Poisson factor of the larger cutoff law. -/
theorem truncatedCauchyAnnulusLaw_conv_truncatedCauchyLaw
    (time density : ℝ≥0) {inner outer : ℝ≥0} (hInner : 0 < inner) (hOrder : inner < outer) :
    truncatedCauchyAnnulusLaw time density inner outer ∗
      (truncatedCauchyLaw time density inner : Measure ℝ) =
      (truncatedCauchyLaw time density outer : Measure ℝ) := by
  have hInner' : 0 < (inner : ℝ) := by exact_mod_cast hInner
  have hOrder' : (inner : ℝ) < outer := by exact_mod_cast hOrder
  let := truncatedCauchyAnnulusLaw_probability time density hInner' hOrder'
  apply Measure.ext_of_charFun
  funext frequency
  rw [charFun_conv, charFun_truncatedCauchyAnnulusLaw time density hInner' hOrder',
    charFun_truncatedCauchyLaw, charFun_truncatedCauchyLaw, ← Complex.exp_add]
  congr 1
  ring

/-- `universalityperturbation2`: the event of no additional jump gives
a measure domination between cutoff laws, with the exact jump intensity. -/
theorem smul_truncatedCauchyLaw_le_larger
    (time density : ℝ≥0) {inner outer : ℝ≥0} (hInner : 0 < inner) (hOrder : inner < outer) :
    ENNReal.ofReal (Real.exp (-(2 * (time : ℝ) * (density : ℝ) *
      ((inner : ℝ)⁻¹ - (outer : ℝ)⁻¹)))) •
        (truncatedCauchyLaw time density inner : Measure ℝ) ≤
      (truncatedCauchyLaw time density outer : Measure ℝ) := by
  have hInner' : 0 < (inner : ℝ) := by exact_mod_cast hInner
  have hOrder' : (inner : ℝ) < outer := by exact_mod_cast hOrder
  have hInv : 0 < (inner : ℝ)⁻¹ - (outer : ℝ)⁻¹ :=
    sub_pos.mpr ((inv_lt_inv₀ (hInner'.trans hOrder') hInner').mpr hOrder')
  let intensity : ℝ := 2 * (time : ℝ) * (density : ℝ) * ((inner : ℝ)⁻¹ - (outer : ℝ)⁻¹)
  have hIntensity : 0 ≤ intensity := by dsimp [intensity]; positivity
  let p := ENNReal.ofReal (Real.exp (-intensity))
  let A := truncatedCauchyAnnulusLaw time density inner outer
  let L : Measure ℝ := truncatedCauchyLaw time density inner
  have hZero : p • Measure.dirac (0 : ℝ) ≤ A := by
    change _ ≤ realCompoundPoissonMeasure (Real.toNNReal intensity) _
    simpa only [p, Real.coe_toNNReal intensity hIntensity] using
      realCompoundPoissonMeasure_ge_zero_jump (Real.toNNReal intensity)
        (cauchyAnnulusJumpMeasure inner outer)
  have hConv : (p • Measure.dirac (0 : ℝ)) ∗ L ≤ A ∗ L :=
    Measure.map_mono (Measure.prod_mono hZero le_rfl) (by fun_prop)
  rwa [Measure.conv_smul_left, Measure.dirac_zero_conv, truncatedCauchyAnnulusLaw_conv_truncatedCauchyLaw
    time density hInner hOrder] at hConv

end LevyProbe
