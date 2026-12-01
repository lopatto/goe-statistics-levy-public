module

public import Gaussian.TruncatedCauchySymbol
public import Gaussian.CompoundPoissonMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The compound-Poisson approximation from Cauchy jumps in a finite annulus. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Interval

namespace LevyProbe

/-- `universalityperturbation2`: the positive-side cutoff Cauchy jump weight. -/
def cauchyJumpWeight (z : ℝ) : ℝ := (z ^ 2)⁻¹

theorem continuousOn_cauchyJumpWeight {inner outer : ℝ} (hInner : 0 < inner) :
    ContinuousOn cauchyJumpWeight (Icc inner outer) :=
  (continuous_id.pow 2).continuousOn.inv₀ fun _ hz =>
    pow_ne_zero 2 (hInner.trans_le hz.1).ne'

theorem integral_cauchyJumpWeight {inner outer : ℝ} (hInner : 0 < inner)
    (hOrder : inner ≤ outer) :
    (∫ z in inner..outer, cauchyJumpWeight z) = inner⁻¹ - outer⁻¹ := by
  have hZero : (0 : ℝ) ∉ [[inner, outer]] := by
    rw [uIcc_of_le hOrder]
    exact fun h => hInner.not_ge h.1
  have h := integral_zpow (a := inner) (b := outer) (n := -2) (Or.inr ⟨by norm_num, hZero⟩)
  norm_num [cauchyJumpWeight] at h ⊢
  simpa only [div_neg, div_one, neg_sub] using h

/-- `universalityperturbation2`: the positive part of the annular jump measure. -/
def cauchyPositiveJumpMeasure (inner outer : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc inner outer)).withDensity fun z => ENNReal.ofReal (cauchyJumpWeight z)

private theorem cauchyPositiveJumpMeasure_univ {inner outer : ℝ}
    (hInner : 0 < inner) (hOrder : inner ≤ outer) :
    cauchyPositiveJumpMeasure inner outer univ = ENNReal.ofReal (inner⁻¹ - outer⁻¹) := by
  have hIntegrable : Integrable cauchyJumpWeight (volume.restrict (Ioc inner outer)) :=
    ((continuousOn_cauchyJumpWeight hInner).intervalIntegrable_of_Icc hOrder).1
  rw [cauchyPositiveJumpMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hIntegrable (Eventually.of_forall fun _ => by
        exact inv_nonneg.mpr (sq_nonneg _)),
    ← intervalIntegral.integral_of_le hOrder, integral_cauchyJumpWeight hInner hOrder]

/-- `universalityperturbation2`: the symmetric unit-mass jump mark in the
annulus `inner < |z| ≤ outer`. -/
def cauchyAnnulusJumpMeasure (inner outer : ℝ) : Measure ℝ :=
  let M := inner⁻¹ - outer⁻¹
  let ν := cauchyPositiveJumpMeasure inner outer
  ENNReal.ofReal ((2 * M)⁻¹) • (ν + ν.map fun z => -z)

theorem cauchyAnnulusJumpMeasure_probability {inner outer : ℝ}
    (hInner : 0 < inner) (hOrder : inner < outer) :
    IsProbabilityMeasure (cauchyAnnulusJumpMeasure inner outer) := by
  have hM : 0 < inner⁻¹ - outer⁻¹ :=
    sub_pos.mpr ((inv_lt_inv₀ (hInner.trans hOrder) hInner).mpr hOrder)
  constructor
  rw [cauchyAnnulusJumpMeasure, smul_apply, add_apply, Measure.map_apply
    (by fun_prop) MeasurableSet.univ, preimage_univ, cauchyPositiveJumpMeasure_univ hInner hOrder.le]
  simp only [smul_eq_mul]
  rw [← ENNReal.ofReal_add hM.le hM.le, ← ENNReal.ofReal_mul (by positivity),
    ← two_mul, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

private theorem charFun_add_of_finite (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (frequency : ℝ) :
    charFun (μ + ν) frequency = charFun μ frequency + charFun ν frequency := by
  simp only [charFun_apply_real]
  apply integral_add_measure
  all_goals
    refine (integrable_const (1 : ℝ)).mono (by fun_prop) (Eventually.of_forall fun z => ?_)
    simp only [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, norm_one, le_refl]

private theorem re_charFun_cauchyPositiveJumpMeasure {inner outer : ℝ}
    (hOrder : inner ≤ outer) (frequency : ℝ)
    [IsFiniteMeasure (cauchyPositiveJumpMeasure inner outer)] :
    (charFun (cauchyPositiveJumpMeasure inner outer) frequency).re =
      ∫ z in inner..outer, cauchyJumpWeight z * Real.cos (frequency * z) := by
  have hInt : Integrable (fun z : ℝ => Complex.exp ((frequency : ℂ) * z * Complex.I))
      (cauchyPositiveJumpMeasure inner outer) :=
    (integrable_const (1 : ℝ)).mono (by fun_prop) (Eventually.of_forall fun z => by
      simp only [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, norm_one, le_refl])
  rw [charFun_apply_real, ← RCLike.re_to_complex, ← integral_re hInt]
  simp_rw [RCLike.re_to_complex, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  unfold cauchyPositiveJumpMeasure
  have hWeight : Measurable (fun z => ENNReal.ofReal (cauchyJumpWeight z)) := by
    unfold cauchyJumpWeight
    fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hWeight (by simp)]
  simp only [smul_eq_mul, cauchyJumpWeight, ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _)),
    intervalIntegral.integral_of_le hOrder]

private theorem charFun_cauchyAnnulusJumpMeasure {inner outer : ℝ}
    (hInner : 0 < inner) (hOrder : inner < outer) (frequency : ℝ) :
    charFun (cauchyAnnulusJumpMeasure inner outer) frequency =
      ((inner⁻¹ - outer⁻¹)⁻¹ * ∫ z in inner..outer, cauchyJumpWeight z * Real.cos (frequency * z) : ℝ) := by
  let ν := cauchyPositiveJumpMeasure inner outer
  have hM : 0 < inner⁻¹ - outer⁻¹ :=
    sub_pos.mpr ((inv_lt_inv₀ (hInner.trans hOrder) hInner).mpr hOrder)
  let : IsFiniteMeasure ν :=
    ⟨(cauchyPositiveJumpMeasure_univ hInner hOrder.le).trans_lt ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure (ν.map fun z => -z) := ⟨by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
    exact measure_lt_top ν _⟩
  have hReflect : charFun (ν.map fun z => -z) frequency = charFun ν (-frequency) := by
    simpa only [neg_one_mul] using charFun_map_mul (μ := ν) (-1) frequency
  unfold cauchyAnnulusJumpMeasure
  change charFun (ENNReal.ofReal ((2 * (inner⁻¹ - outer⁻¹))⁻¹) •
    (ν + ν.map fun z => -z)) frequency = _
  rw [charFun_apply_real, integral_smul_measure, ← charFun_apply_real, charFun_add_of_finite, hReflect,
    charFun_neg, Complex.add_conj, ENNReal.toReal_ofReal (by positivity), Complex.real_smul,
    re_charFun_cauchyPositiveJumpMeasure hOrder.le]
  norm_cast
  field_simp [hM.ne']

private theorem truncatedCauchySymbol_sub_annulus {density inner outer : ℝ} (hInner : 0 < inner)
    (hOrder : inner ≤ outer) (frequency : ℝ) :
    truncatedCauchySymbol density outer frequency - truncatedCauchySymbol density inner frequency =
      2 * density * ∫ z in inner..outer, cauchyJumpWeight z * (1 - Real.cos (frequency * z)) := by
  let f (z : ℝ) := (Real.sinc (frequency * z / 2)) ^ 2
  have hContinuous : Continuous f := (Real.continuous_sinc.comp (by fun_prop)).pow 2
  unfold truncatedCauchySymbol
  change density * frequency ^ 2 * (∫ z in 0..outer, f z) -
    density * frequency ^ 2 * (∫ z in 0..inner, f z) = _
  rw [← mul_sub, ← intervalIntegral.integral_add_adjacent_intervals
    (hContinuous.intervalIntegrable 0 inner) (hContinuous.intervalIntegrable inner outer)]
  rw [add_sub_cancel_left, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_Ioo_of_le hOrder fun z hz => ?_
  dsimp [f, cauchyJumpWeight]
  rcases eq_or_ne frequency 0 with rfl | hFreq
  · simp
  have hz₀ : z ≠ 0 := (hInner.trans hz.1).ne'
  have hArg : frequency * z / 2 ≠ 0 := div_ne_zero (mul_ne_zero hFreq hz₀) (by norm_num)
  have hCos : 1 - Real.cos (frequency * z) = 2 * (Real.sin (frequency * z / 2)) ^ 2 := by
    have hSin := Real.sin_sq_eq_half_sub (frequency * z / 2)
    rw [show 2 * (frequency * z / 2) = frequency * z by ring] at hSin
    linarith only [hSin]
  rw [Real.sinc_of_ne_zero hArg, hCos]
  field_simp [hFreq, hz₀]

/-- `universalityperturbation2`: the finite-jump approximation to the
cutoff Cauchy law. Both time and density enter the Poisson intensity. -/
def truncatedCauchyAnnulusLaw (time density : ℝ≥0) (inner outer : ℝ) : Measure ℝ :=
  realCompoundPoissonMeasure
    (Real.toNNReal (2 * (time : ℝ) * (density : ℝ) * (inner⁻¹ - outer⁻¹)))
    (cauchyAnnulusJumpMeasure inner outer)

theorem truncatedCauchyAnnulusLaw_probability (time density : ℝ≥0) {inner outer : ℝ}
    (hInner : 0 < inner) (hOrder : inner < outer) :
    IsProbabilityMeasure (truncatedCauchyAnnulusLaw time density inner outer) := by
  let := cauchyAnnulusJumpMeasure_probability hInner hOrder
  unfold truncatedCauchyAnnulusLaw
  infer_instance

/-- `universalityperturbation2`: the exact characteristic exponent of
the finite-jump approximation is the difference of the two cutoff symbols. -/
theorem charFun_truncatedCauchyAnnulusLaw (time density : ℝ≥0) {inner outer : ℝ}
    (hInner : 0 < inner) (hOrder : inner < outer) (frequency : ℝ) :
    charFun (truncatedCauchyAnnulusLaw time density inner outer) frequency =
      Complex.exp (-(time : ℝ) *
        (truncatedCauchySymbol density outer frequency - truncatedCauchySymbol density inner frequency)) := by
  let := cauchyAnnulusJumpMeasure_probability hInner hOrder
  have hM : 0 < inner⁻¹ - outer⁻¹ :=
    sub_pos.mpr ((inv_lt_inv₀ (hInner.trans hOrder) hInner).mpr hOrder)
  have hWeight := (continuousOn_cauchyJumpWeight hInner).intervalIntegrable_of_Icc (μ := volume) hOrder.le
  have hCos : IntervalIntegrable (fun z => cauchyJumpWeight z * Real.cos (frequency * z))
      volume inner outer :=
    ((continuousOn_cauchyJumpWeight hInner).mul (by fun_prop)).intervalIntegrable_of_Icc hOrder.le
  unfold truncatedCauchyAnnulusLaw
  rw [charFun_realCompoundPoissonMeasure, charFun_cauchyAnnulusJumpMeasure hInner hOrder,
    ← Complex.ofReal_sub (truncatedCauchySymbol density outer frequency)
      (truncatedCauchySymbol density inner frequency), truncatedCauchySymbol_sub_annulus hInner hOrder.le]
  have hSplit : (∫ z in inner..outer, cauchyJumpWeight z * (1 - Real.cos (frequency * z))) =
      inner⁻¹ - outer⁻¹ - ∫ z in inner..outer, cauchyJumpWeight z * Real.cos (frequency * z) := by
    simp_rw [mul_sub, mul_one]
    rw [intervalIntegral.integral_sub hWeight hCos, integral_cauchyJumpWeight hInner hOrder.le]
  rw [hSplit]
  congr 1
  let intensity : ℝ := 2 * (time : ℝ) * (density : ℝ) * (inner⁻¹ - outer⁻¹)
  have hIntensity : 0 ≤ intensity := by dsimp [intensity]; positivity
  have hCast := congrArg Complex.ofReal (Real.coe_toNNReal intensity hIntensity)
  rw [show (((Real.toNNReal intensity : ℝ≥0) : ℝ) : ℂ) = (intensity : ℂ) from hCast]
  let M := inner⁻¹ - outer⁻¹
  let J := ∫ z in inner..outer, cauchyJumpWeight z * Real.cos (frequency * z)
  have hAlgebra : intensity * (M⁻¹ * J - 1) =
      -(time : ℝ) * (2 * (density : ℝ) * (M - J)) := by
    change (2 * (time : ℝ) * (density : ℝ) * M) * (M⁻¹ * J - 1) = _
    calc
      _ = 2 * (time : ℝ) * (density : ℝ) * (M * M⁻¹ * J - M) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hM.ne', one_mul]; ring
  exact_mod_cast hAlgebra

end LevyProbe
