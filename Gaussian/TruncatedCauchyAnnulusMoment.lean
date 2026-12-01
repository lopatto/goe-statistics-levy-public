module

public import Gaussian.TruncatedCauchyAnnulus
public import Gaussian.CompoundPoissonMoment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Uniform exponential moments for the annular approximations. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace LevyProbe

private theorem intervalIntegrable_cauchyWeight_mul_exp {inner outer : ℝ}
    (hInner : 0 < inner) (hOrder : inner ≤ outer) (q : ℝ) :
    IntervalIntegrable (fun z => cauchyJumpWeight z * Real.exp (q * z)) volume inner outer :=
  ((continuousOn_cauchyJumpWeight hInner).mul (by fun_prop)).intervalIntegrable_of_Icc hOrder

private theorem intervalIntegrable_cauchyWeight_mul_cosh {inner outer : ℝ}
    (hInner : 0 < inner) (hOrder : inner ≤ outer) (q : ℝ) :
    IntervalIntegrable (fun z => cauchyJumpWeight z * Real.cosh (q * z)) volume inner outer :=
  ((continuousOn_cauchyJumpWeight hInner).mul (by fun_prop)).intervalIntegrable_of_Icc hOrder

private theorem cauchyJumpWeight_nonneg (z : ℝ) : 0 ≤ cauchyJumpWeight z :=
  inv_nonneg.mpr (sq_nonneg _)

private theorem lintegral_cauchyPositiveJumpMeasure_exp {inner outer : ℝ}
    (hInner : 0 < inner) (hOrder : inner ≤ outer) (q : ℝ) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (q * z)) ∂(cauchyPositiveJumpMeasure inner outer)) =
      ENNReal.ofReal (∫ z in inner..outer, cauchyJumpWeight z * Real.exp (q * z)) := by
  have hWeight : Measurable (fun z => ENNReal.ofReal (cauchyJumpWeight z)) := by
    unfold cauchyJumpWeight
    fun_prop
  rw [cauchyPositiveJumpMeasure, lintegral_withDensity_eq_lintegral_mul _ hWeight (by fun_prop)]
  simp_rw [Pi.mul_apply, ← ENNReal.ofReal_mul (cauchyJumpWeight_nonneg _)]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (intervalIntegrable_cauchyWeight_mul_exp hInner hOrder q).1
    (Eventually.of_forall fun z => mul_nonneg (cauchyJumpWeight_nonneg z) (Real.exp_nonneg _)),
    ← intervalIntegral.integral_of_le hOrder]

private theorem lintegral_cauchyAnnulusJumpMeasure_exp {inner outer : ℝ}
    (hInner : 0 < inner) (hOrder : inner < outer) (q : ℝ) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (q * z)) ∂(cauchyAnnulusJumpMeasure inner outer)) =
      ENNReal.ofReal ((inner⁻¹ - outer⁻¹)⁻¹ *
        ∫ z in inner..outer, cauchyJumpWeight z * Real.cosh (q * z)) := by
  let ν := cauchyPositiveJumpMeasure inner outer
  let M := inner⁻¹ - outer⁻¹
  have hM : 0 < M :=
    sub_pos.mpr ((inv_lt_inv₀ (hInner.trans hOrder) hInner).mpr hOrder)
  have hPos (a : ℝ) : 0 ≤ ∫ z in inner..outer, cauchyJumpWeight z * Real.exp (a * z) :=
    intervalIntegral.integral_nonneg_of_forall hOrder.le fun z =>
      mul_nonneg (cauchyJumpWeight_nonneg z) (Real.exp_nonneg _)
  have hReflection :
      (∫⁻ z, ENNReal.ofReal (Real.exp (q * z)) ∂(ν.map fun y => -y)) =
        ∫⁻ z, ENNReal.ofReal (Real.exp ((-q) * z)) ∂ν := by
    rw [lintegral_map (by fun_prop) (by fun_prop)]
    simp only [mul_neg, neg_mul]
  have hSum :
      (∫ z in inner..outer, cauchyJumpWeight z * Real.exp (q * z)) +
      (∫ z in inner..outer, cauchyJumpWeight z * Real.exp ((-q) * z)) =
      2 * ∫ z in inner..outer, cauchyJumpWeight z * Real.cosh (q * z) := by
    rw [← intervalIntegral.integral_add
      (intervalIntegrable_cauchyWeight_mul_exp hInner hOrder.le q)
      (intervalIntegrable_cauchyWeight_mul_exp hInner hOrder.le (-q)),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le hOrder.le
    intro z _
    simp only [Real.cosh_eq, neg_mul]
    ring
  change (∫⁻ z, ENNReal.ofReal (Real.exp (q * z)) ∂(ENNReal.ofReal ((2 * M)⁻¹) •
    (ν + ν.map fun y => -y))) = _
  rw [lintegral_smul_measure, lintegral_add_measure, hReflection,
    lintegral_cauchyPositiveJumpMeasure_exp hInner hOrder.le,
    lintegral_cauchyPositiveJumpMeasure_exp hInner hOrder.le,
    ← ENNReal.ofReal_add (hPos q) (hPos (-q)), smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), hSum]
  congr 1
  change (2 * M)⁻¹ * (2 * _) = M⁻¹ * _
  rw [mul_inv_rev]
  ring

private theorem real_cosh_sub_one_le_sq {x : ℝ} (hx : |x| ≤ 1) : Real.cosh x - 1 ≤ x^2 := by
  have hExp := Real.norm_exp_sub_one_sub_id_le (x := x) (by simpa only [Real.norm_eq_abs] using hx)
  have hNeg : ‖-x‖ ≤ 1 := by simpa only [norm_neg, Real.norm_eq_abs] using hx
  have hExpNeg := Real.norm_exp_sub_one_sub_id_le hNeg
  have hUpper := (le_abs_self (Real.exp x - 1 - x)).trans (by simpa only [Real.norm_eq_abs, sq_abs] using hExp)
  have hUpperNeg := (le_abs_self (Real.exp (-x) - 1 - -x)).trans
    (by simpa only [Real.norm_eq_abs, sq_abs, neg_sq] using hExpNeg)
  rw [Real.cosh_eq]
  linarith only [hUpper, hUpperNeg]

/-- `universalityperturbation2`: uniform exponential moment under an
annular cutoff. The right side no longer depends on the inner cutoff. -/
theorem lintegral_exp_truncatedCauchyAnnulusLaw_le
    (time density : ℝ≥0) {inner outer : ℝ}
    (hInner : 0 < inner) (hOrder : inner < outer) {q : ℝ} (hq : |q| * outer ≤ 1) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (q * z)) ∂(truncatedCauchyAnnulusLaw time density inner outer)) ≤
      ENNReal.ofReal (Real.exp (2 * (time : ℝ) * (density : ℝ) * q^2 * outer)) := by
  let _ := cauchyAnnulusJumpMeasure_probability hInner hOrder
  let M := inner⁻¹ - outer⁻¹
  have hM : 0 < M :=
    sub_pos.mpr ((inv_lt_inv₀ (hInner.trans hOrder) hInner).mpr hOrder)
  let J := ∫ z in inner..outer, cauchyJumpWeight z * Real.cosh (q * z)
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg_of_forall hOrder.le fun z =>
    mul_nonneg (cauchyJumpWeight_nonneg z) ((zero_le_one : (0 : ℝ) ≤ 1).trans (Real.one_le_cosh _))
  let intensity : ℝ := 2 * (time : ℝ) * (density : ℝ) * M
  have hIntensity : 0 ≤ intensity := by dsimp [intensity]; positivity
  change (∫⁻ z, ENNReal.ofReal (Real.exp (q * z)) ∂
    (realCompoundPoissonMeasure (Real.toNNReal intensity) (cauchyAnnulusJumpMeasure inner outer))) ≤ _
  rw [lintegral_exp_realCompoundPoissonMeasure _ _ q (mul_nonneg (inv_nonneg.mpr hM.le) hJ)
    (lintegral_cauchyAnnulusJumpMeasure_exp hInner hOrder q), Real.coe_toNNReal intensity hIntensity]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  change (2 * (time : ℝ) * (density : ℝ) * M) * (M⁻¹ * J - 1) ≤ _
  have hEq : (2 * (time : ℝ) * (density : ℝ) * M) * (M⁻¹ * J - 1) =
      2 * (time : ℝ) * (density : ℝ) * (J - M) := by
    calc
      _ = 2 * (time : ℝ) * (density : ℝ) * (M * M⁻¹ * J - M) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hM.ne', one_mul]
  rw [hEq, mul_assoc (2 * (time : ℝ) * (density : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hJM : J - M = ∫ z in inner..outer, cauchyJumpWeight z * (Real.cosh (q * z) - 1) := by
    simp_rw [mul_sub, mul_one]
    rw [intervalIntegral.integral_sub (intervalIntegrable_cauchyWeight_mul_cosh hInner hOrder.le q)
      ((continuousOn_cauchyJumpWeight hInner).intervalIntegrable_of_Icc hOrder.le),
      integral_cauchyJumpWeight hInner hOrder.le]
  rw [hJM]
  have hBound := intervalIntegral.integral_mono_on (μ := volume) hOrder.le
    ((intervalIntegrable_cauchyWeight_mul_cosh hInner hOrder.le q).sub
      ((continuousOn_cauchyJumpWeight hInner).intervalIntegrable_of_Icc hOrder.le))
    (continuous_const.intervalIntegrable inner outer)
    (g := fun _ => q^2) fun z hz => by
      have hz₀ := hInner.trans_le hz.1
      have hArg : |q * z| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hz₀.le]
        exact (mul_le_mul_of_nonneg_left hz.2 (abs_nonneg _)).trans hq
      change cauchyJumpWeight z * Real.cosh (q * z) - cauchyJumpWeight z ≤ q^2
      rw [show cauchyJumpWeight z * Real.cosh (q * z) - cauchyJumpWeight z =
        cauchyJumpWeight z * (Real.cosh (q * z) - 1) by ring]
      calc
        _ ≤ cauchyJumpWeight z * (q * z)^2 :=
          mul_le_mul_of_nonneg_left (real_cosh_sub_one_le_sq hArg) (cauchyJumpWeight_nonneg z)
        _ = _ := by unfold cauchyJumpWeight; field_simp [hz₀.ne']
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hBound
  have hBound' : (∫ z in inner..outer, cauchyJumpWeight z * (Real.cosh (q * z) - 1)) ≤
      (outer - inner) * q^2 := by simpa only [mul_sub, mul_one] using hBound
  exact hBound'.trans (by nlinarith only [mul_nonneg hInner.le (sq_nonneg q)])

end LevyProbe
