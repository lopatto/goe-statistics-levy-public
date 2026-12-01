module

public import Gaussian.CauchyTailJumpMeasure
public import Gaussian.CauchyFullSymbol
public import Gaussian.TruncatedCauchyLaw
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Recovering the full Cauchy law by adding the omitted compound-Poisson jumps. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace LevyProbe

private theorem integrable_cauchyTail_cos {cutoff : ℝ} (hCutoff : 0 < cutoff) (frequency : ℝ) :
    IntegrableOn (fun z => cauchyJumpWeight z * Real.cos (frequency * z)) (Ioi cutoff) := by
  have hInt : Integrable cauchyJumpWeight (volume.restrict (Ioi cutoff)) :=
    integrableOn_cauchyJumpWeight_Ioi hCutoff
  refine Integrable.mono hInt (by unfold cauchyJumpWeight; fun_prop) (Eventually.of_forall fun z => ?_)
  simpa only [norm_mul, Real.norm_eq_abs, mul_one] using
    (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (frequency * z))
      (abs_nonneg (cauchyJumpWeight z)))

private theorem integrable_rightTail_exp {cutoff : ℝ} (hCutoff : 0 < cutoff) (frequency : ℝ) :
    Integrable (fun z : ℝ => (cauchyRightTailWeight cutoff z : ℂ) *
      Complex.exp ((frequency : ℂ) * z * Complex.I)) := by
  have hRight := integrable_cauchyRightTailWeight hCutoff
  have hComplex : Integrable (fun z => (cauchyRightTailWeight cutoff z : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hRight
  refine hRight.mono (hComplex.aestronglyMeasurable.mul (by fun_prop)) (Eventually.of_forall fun z => ?_)
  rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]

private theorem integral_reflected_rightTail_exp {cutoff : ℝ} (frequency : ℝ) :
    (∫ z : ℝ, (cauchyRightTailWeight cutoff (-z) : ℂ) *
      Complex.exp ((frequency : ℂ) * z * Complex.I)) =
    ∫ z : ℝ, (cauchyRightTailWeight cutoff z : ℂ) *
      Complex.exp ((-frequency : ℂ) * z * Complex.I) := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun z : ℝ => (cauchyRightTailWeight cutoff z : ℂ) *
      Complex.exp ((-frequency : ℂ) * z * Complex.I))
  simpa only [MeasurableEquiv.neg_apply, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg] using h

private theorem exp_mul_I_add_neg_eq_two_cos (a : ℝ) :
    Complex.exp ((a : ℂ) * Complex.I) + Complex.exp (-(a : ℂ) * Complex.I) =
      (2 : ℂ) * (Real.cos a : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  ring

/-- `universalityperturbation2`: the characteristic transform of a
single omitted jump, with its inverse-square density normalization. -/
theorem charFun_cauchyTailJumpMeasure {cutoff : ℝ} (hCutoff : 0 < cutoff) (frequency : ℝ) :
    charFun (cauchyTailJumpMeasure cutoff) frequency =
      (cutoff * ∫ z in Ioi cutoff, cauchyJumpWeight z * Real.cos (frequency * z) : ℝ) := by
  have hPos := integrable_rightTail_exp hCutoff frequency
  have hNeg := integrable_rightTail_exp hCutoff (-frequency)
  have hLeft : Integrable (fun z : ℝ => (cauchyRightTailWeight cutoff (-z) : ℂ) *
      Complex.exp ((frequency : ℂ) * z * Complex.I)) := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hNeg
    simpa only [Function.comp_def, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg] using h
  have hDensityMeas : Measurable (fun x => ENNReal.ofReal (cauchyTailJumpDensity cutoff x)) :=
    ENNReal.measurable_ofReal.comp (measurable_cauchyTailJumpDensity cutoff)
  rw [charFun_apply_real, cauchyTailJumpMeasure,
    integral_withDensity_eq_integral_toReal_smul hDensityMeas (by simp)]
  simp_rw [ENNReal.toReal_ofReal (cauchyTailJumpDensity_nonneg hCutoff.le _), Complex.real_smul,
    cauchyTailJumpDensity_eq_add hCutoff, Complex.ofReal_mul, Complex.ofReal_add]
  have hFactor (z : ℝ) : ((cutoff / 2 : ℝ) : ℂ) *
      ((cauchyRightTailWeight cutoff z : ℂ) + (cauchyRightTailWeight cutoff (-z) : ℂ)) *
        Complex.exp ((frequency : ℂ) * z * Complex.I) =
      ((cutoff / 2 : ℝ) : ℂ) * ((cauchyRightTailWeight cutoff z : ℂ) *
        Complex.exp ((frequency : ℂ) * z * Complex.I) + (cauchyRightTailWeight cutoff (-z) : ℂ) *
        Complex.exp ((frequency : ℂ) * z * Complex.I)) := by ring
  simp_rw [hFactor, integral_const_mul]
  rw [integral_add hPos hLeft, integral_reflected_rightTail_exp]
  have hRef : Integrable (fun z : ℝ => (cauchyRightTailWeight cutoff z : ℂ) *
      Complex.exp ((-frequency : ℂ) * z * Complex.I)) := by simpa only [Complex.ofReal_neg] using hNeg
  rw [← integral_add hPos hRef]
  have hPoint (z : ℝ) : (cauchyRightTailWeight cutoff z : ℂ) *
        Complex.exp ((frequency : ℂ) * z * Complex.I) +
      (cauchyRightTailWeight cutoff z : ℂ) * Complex.exp ((-frequency : ℂ) * z * Complex.I) =
      (2 : ℂ) * ((cauchyRightTailWeight cutoff z * Real.cos (frequency * z) : ℝ) : ℂ) := by
    have hMinus : (-frequency : ℂ) * z * Complex.I =
        -((frequency * z : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [← mul_add, hMinus, ← Complex.ofReal_mul frequency z,
      exp_mul_I_add_neg_eq_two_cos, Complex.ofReal_mul]
    ring
  simp_rw [hPoint, integral_const_mul, integral_complex_ofReal]
  have hIntegral : (∫ z : ℝ, cauchyRightTailWeight cutoff z * Real.cos (frequency * z)) =
      ∫ z in Ioi cutoff, cauchyJumpWeight z * Real.cos (frequency * z) := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with z
    unfold cauchyRightTailWeight
    by_cases hz : z ∈ Ioi cutoff <;> simp [hz]
  rw [hIntegral]
  push_cast
  ring

private theorem cauchy_full_symbol_split {cutoff : ℝ} (hCutoff : 0 < cutoff) (frequency : ℝ) :
    Real.pi * |frequency| / 2 =
      (∫ z in 0..cutoff, (1 - Real.cos (frequency * z)) / z^2) +
        (cutoff⁻¹ - ∫ z in Ioi cutoff, cauchyJumpWeight z * Real.cos (frequency * z)) := by
  let f (z : ℝ) := (1 - Real.cos (frequency * z)) / z^2
  have hInt := (integral_one_sub_cos_div_sq frequency).1
  have hUnion : Ioc 0 cutoff ∪ Ioi cutoff = Ioi 0 := Ioc_union_Ioi_eq_Ioi hCutoff.le
  have hDis : Disjoint (Ioc 0 cutoff) (Ioi cutoff) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.not_ge h₁.2
  have hRaw : (∫ z in Ioi 0, f z) = Real.pi * |frequency| / 2 :=
    integral_one_sub_cos_div_sq_Ioi frequency
  rw [← hUnion, setIntegral_union hDis measurableSet_Ioi hInt.integrableOn hInt.integrableOn,
    ← intervalIntegral.integral_of_le hCutoff.le] at hRaw
  have hPoint (z : ℝ) : f z =
      cauchyJumpWeight z - cauchyJumpWeight z * Real.cos (frequency * z) := by
    unfold f cauchyJumpWeight
    rw [div_eq_mul_inv]
    ring
  have hIntegral : (∫ z in Ioi cutoff, f z) =
      cutoff⁻¹ - ∫ z in Ioi cutoff, cauchyJumpWeight z * Real.cos (frequency * z) := by
    calc
      _ = ∫ z in Ioi cutoff, cauchyJumpWeight z -
          cauchyJumpWeight z * Real.cos (frequency * z) :=
        setIntegral_congr_fun measurableSet_Ioi fun z _ => hPoint z
      _ = _ := by
        rw [integral_sub (integrableOn_cauchyJumpWeight_Ioi hCutoff)
          (integrable_cauchyTail_cos hCutoff frequency), integral_cauchyJumpWeight_Ioi hCutoff]
  rw [hIntegral] at hRaw
  exact hRaw.symm

/-- `universalityperturbation2`: the omitted jumps have finite Poisson
intensity `2 * time * density / cutoff`. -/
def cauchyTailJumpIntensity (time density cutoff : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ))

/-- `universalityperturbation2`: reinstating the large jumps recovers the
exact full Cauchy law of scale `π * density * time`. -/
theorem cauchyTailCompoundPoisson_conv_truncatedCauchyLaw
    (time density : ℝ≥0) {cutoff : ℝ≥0} (hCutoff : 0 < cutoff) :
    realCompoundPoissonMeasure (cauchyTailJumpIntensity time density cutoff)
        (cauchyTailJumpMeasure cutoff) ∗ (truncatedCauchyLaw time density cutoff : Measure ℝ) =
      cauchyMeasure 0 (Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))) := by
  have hη : 0 < (cutoff : ℝ) := by exact_mod_cast hCutoff
  let _ := cauchyTailJumpMeasure_probability hη
  apply Measure.ext_of_charFun
  funext frequency
  rw [charFun_conv, charFun_realCompoundPoissonMeasure, charFun_cauchyTailJumpMeasure hη,
    charFun_truncatedCauchyLaw, charFun_cauchyMeasure_zero, ← Complex.exp_add]
  congr 1
  have hIntensity : (cauchyTailJumpIntensity time density cutoff : ℝ) =
      2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ) := Real.coe_toNNReal _ (by positivity)
  have hScale : (Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ)) : ℝ) =
      Real.pi * (density : ℝ) * (time : ℝ) := Real.coe_toNNReal _ (by positivity)
  rw [congrArg Complex.ofReal hIntensity, hScale]
  have hAlgebra :
      2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ) *
        ((cutoff : ℝ) * (∫ z in Ioi (cutoff : ℝ), cauchyJumpWeight z * Real.cos (frequency * z)) - 1) +
      (-(time : ℝ) * truncatedCauchySymbol density cutoff frequency) =
        -(Real.pi * (density : ℝ) * (time : ℝ)) * |frequency| := by
    let A := ∫ z in 0..(cutoff : ℝ), (1 - Real.cos (frequency * z)) / z^2
    let B := ∫ z in Ioi (cutoff : ℝ), cauchyJumpWeight z * Real.cos (frequency * z)
    have hSplit : Real.pi * |frequency| / 2 = A + ((cutoff : ℝ)⁻¹ - B) :=
      cauchy_full_symbol_split hη frequency
    rw [truncatedCauchySymbol_integral hη.le]
    change 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ) * ((cutoff : ℝ) * B - 1) +
        (-(time : ℝ) * (2 * (density : ℝ) * A)) = _
    calc
      _ = -(2 * (time : ℝ) * (density : ℝ)) * (A + ((cutoff : ℝ)⁻¹ - B)) := by
        field_simp [hη.ne']
        ring
      _ = _ := by rw [← hSplit]; ring
  exact_mod_cast hAlgebra

end LevyProbe
