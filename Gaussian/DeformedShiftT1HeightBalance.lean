module

public import Gaussian.ShiftDeletionHeightIntegrals
public import Gaussian.ShiftInverseHeightIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive height integrals in the shift trace estimate. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- The three positive-height estimates in the diagonal trace expansion. -/
def deformedShiftT1HeightEnvelope (U V W y : ℝ) : ℝ :=
  U*Real.sqrt (1/y^3)+V*(y⁻¹)^2+W*y⁻¹

theorem continuousOn_deformedShiftT1HeightEnvelope {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (U V W : ℝ) : ContinuousOn (deformedShiftT1HeightEnvelope U V W) [[a,b]] := by
  have hPos (y : ℝ) (hy : y ∈ [[a,b]]) : 0 < y := by
    rw [uIcc_of_le hab] at hy
    exact ha.trans_le hy.1
  have hPow : ContinuousOn (fun y : ℝ => 1/y^3) [[a,b]] :=
    continuousOn_const.div (continuousOn_id.pow 3) (fun y hy => pow_ne_zero _ (hPos y hy).ne')
  have hInv : ContinuousOn (fun y : ℝ => y⁻¹) [[a,b]] :=
    continuousOn_id.inv₀ (fun y hy => (hPos y hy).ne')
  unfold deformedShiftT1HeightEnvelope
  exact ((continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hPow)).add
    (continuousOn_const.mul (hInv.pow 2))).add (continuousOn_const.mul hInv)

private theorem height_mul_deformedShiftT1HeightEnvelope {U V W y : ℝ} (hy : 0 < y) :
    y*deformedShiftT1HeightEnvelope U V W y = U/(Real.sqrt y)+V/y+W := by
  have hRoot : y*Real.sqrt (1/y^3) = (Real.sqrt y)⁻¹ := by
    rw [height_mul_sqrt_div_height_cube_eq (by norm_num : (0:ℝ) ≤ 1) hy,
      Real.sqrt_one,one_mul,show -(1:ℝ)/2 = -((1:ℝ)/2) by ring,Real.rpow_neg hy.le,← Real.sqrt_eq_rpow]
  unfold deformedShiftT1HeightEnvelope
  rw [mul_add,mul_add,mul_left_comm y U,mul_left_comm y V,mul_left_comm y W,hRoot]
  field_simp [hy.ne', (Real.sqrt_pos.mpr hy).ne']

/-- Below the splitting height, the almost-analytic factor of height
makes the leading singularity integrable. The weaker inverse-square
error contributes only a logarithm of the lower cutoffs. -/
theorem deformedShiftT1_lower_height_balance {a q U V W : ℝ}
    (ha : 0 < a) (haq : a ≤ q) (hU : 0 ≤ U) (hW : 0 ≤ W) :
    (1/q)*(∫ y in a..q, y*deformedShiftT1HeightEnvelope U V W y) ≤
      2*U/Real.sqrt q+V/q*Real.log (q/a)+W := by
  have hq := ha.trans_le haq
  have hPos (y : ℝ) (hy : y ∈ [[a,q]]) : 0 < y := by
    rw [uIcc_of_le haq] at hy
    exact ha.trans_le hy.1
  have hSq : ContinuousOn (fun y : ℝ => Real.sqrt (1/y^3)) [[a,q]] :=
    Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.div (continuousOn_id.pow 3) (fun y hy => pow_ne_zero _ (hPos y hy).ne'))
  have hInv : ContinuousOn (fun y : ℝ => y⁻¹) [[a,q]] :=
    continuousOn_id.inv₀ (fun y hy => (hPos y hy).ne')
  have hI : (∫ y in a..q, y*deformedShiftT1HeightEnvelope U V W y) =
      U*(2*(Real.sqrt q-Real.sqrt a))+V*Real.log (q/a)+(q-a)*W := by
    rw [intervalIntegral.integral_congr (g := fun y => U*(y*Real.sqrt (1/y^3))+V*y⁻¹+W)
      (fun y hy => by
        have hp := hPos y hy
        unfold deformedShiftT1HeightEnvelope
        field_simp [hp.ne'])]
    have h1 : IntervalIntegrable (fun y => U*(y*Real.sqrt (1/y^3))) volume a q :=
      ((continuousOn_id.mul hSq).intervalIntegrable).const_mul U
    have h2 : IntervalIntegrable (fun y => V*y⁻¹) volume a q := hInv.intervalIntegrable.const_mul V
    have h3 : IntervalIntegrable (fun _ : ℝ => W) volume a q := intervalIntegrable_const
    rw [intervalIntegral.integral_add (h1.add h2) h3,intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral_height_mul_sqrt_div_height_cube (by norm_num : (0:ℝ) ≤ 1) ha haq,
      integral_inv_of_pos ha hq,intervalIntegral.integral_const,smul_eq_mul,Real.sqrt_one, mul_one]
  have hUpper : U*(2*(Real.sqrt q-Real.sqrt a))+V*Real.log (q/a)+(q-a)*W ≤
      U*(2*Real.sqrt q)+V*Real.log (q/a)+q*W := by
    have h1 := mul_nonneg hU (Real.sqrt_nonneg a)
    have h2 := mul_nonneg ha.le hW
    linarith only [h1,h2]
  rw [hI]
  refine (mul_le_mul_of_nonneg_left hUpper (by positivity)).trans_eq ?_
  have hRoot : (Real.sqrt q)^2 = q := Real.sq_sqrt hq.le
  field_simp [hq.ne',(Real.sqrt_pos.mpr hq).ne']
  linear_combination (2*U) * hRoot

/-- Above the splitting height, horizontal integration by parts pays
the unweighted height integral and both horizontal contour edges. -/
theorem deformedShiftT1_upper_height_balance {q h U V W : ℝ}
    (hq : 0 < q) (hqh : q ≤ h) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    (∫ y in q..h, deformedShiftT1HeightEnvelope U V W y)+
      q*deformedShiftT1HeightEnvelope U V W q+h*deformedShiftT1HeightEnvelope U V W h ≤
      4*U/Real.sqrt q+3*V/q+(Real.log (h/q)+2)*W := by
  have hh := hq.trans_le hqh
  have hPos (y : ℝ) (hy : y ∈ [[q,h]]) : 0 < y := by
    rw [uIcc_of_le hqh] at hy
    exact hq.trans_le hy.1
  have hSq : ContinuousOn (fun y : ℝ => Real.sqrt (1/y^3)) [[q,h]] :=
    Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.div (continuousOn_id.pow 3) (fun y hy => pow_ne_zero _ (hPos y hy).ne'))
  have hInv : ContinuousOn (fun y : ℝ => y⁻¹) [[q,h]] :=
    continuousOn_id.inv₀ (fun y hy => (hPos y hy).ne')
  have hI : (∫ y in q..h, deformedShiftT1HeightEnvelope U V W y) =
      U*(2*((Real.sqrt q)⁻¹-(Real.sqrt h)⁻¹))+V*(q⁻¹-h⁻¹)+W*Real.log (h/q) := by
    unfold deformedShiftT1HeightEnvelope
    have h1 : IntervalIntegrable (fun y => U*Real.sqrt (1/y^3)) volume q h := hSq.intervalIntegrable.const_mul U
    have h2 : IntervalIntegrable (fun y => V*(y⁻¹)^2) volume q h := (hInv.pow 2).intervalIntegrable.const_mul V
    have h3 : IntervalIntegrable (fun y => W*y⁻¹) volume q h := hInv.intervalIntegrable.const_mul W
    rw [intervalIntegral.integral_add (h1.add h2) h3,intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral_sqrt_div_height_cube (by norm_num : (0:ℝ) ≤ 1) hq hqh,
      integral_inv_height_sq_of_pos hq hh,integral_inv_of_pos hq hh, Real.sqrt_one,mul_one]
  have hEdgeU : U/(Real.sqrt h) ≤ U/(Real.sqrt q) :=
    div_le_div_of_nonneg_left hU (Real.sqrt_pos.mpr hq) (Real.sqrt_le_sqrt hqh)
  have hEdgeV : V/h ≤ V/q := div_le_div_of_nonneg_left hV hq hqh
  have hNonnegU : 0 ≤ U*(Real.sqrt h)⁻¹ := by positivity
  have hNonnegV : 0 ≤ V*h⁻¹ := by positivity
  rw [hI,height_mul_deformedShiftT1HeightEnvelope hq,height_mul_deformedShiftT1HeightEnvelope hh]
  simp only [div_eq_mul_inv] at hEdgeU hEdgeV ⊢
  linarith only [hEdgeU,hEdgeV,hNonnegU,hNonnegV]

end LevyProbe
