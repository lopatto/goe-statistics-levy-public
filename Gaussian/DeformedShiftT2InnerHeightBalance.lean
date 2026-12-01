module

public import Gaussian.DeformedShiftT1HeightBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Height integration of the three inner T2 error profiles. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

private def rootProfile (y : ℝ) : ℝ := Real.sqrt (1/y^3)

private def extraProfile (y : ℝ) : ℝ := y⁻¹*rootProfile y

/-- Replacing the expected Schur denominator by its time contribution
leaves these three scalar inner T2 height profiles. -/
def deformedShiftT2InnerHeightEnvelope (U V R y : ℝ) : ℝ :=
  deformedShiftT1HeightEnvelope 0 U V y+R*(y⁻¹*Real.sqrt (1/y^3))

private theorem continuousOn_rootProfile {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn rootProfile [[a,b]] := by
  apply Real.continuous_sqrt.comp_continuousOn
  exact continuousOn_const.div (continuousOn_id.pow 3) fun y hy => by
    rw [uIcc_of_le hab] at hy
    exact pow_ne_zero _ (ha.trans_le hy.1).ne'

private theorem continuousOn_extraProfile {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn extraProfile [[a,b]] := by
  refine (continuousOn_id.inv₀ ?_).mul (continuousOn_rootProfile ha hab)
  intro y hy
  rw [uIcc_of_le hab] at hy
  exact (ha.trans_le hy.1).ne'

theorem continuousOn_deformedShiftT2InnerHeightEnvelope {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (U V R : ℝ) : ContinuousOn (deformedShiftT2InnerHeightEnvelope U V R) [[a,b]] :=
  (continuousOn_deformedShiftT1HeightEnvelope ha hab 0 U V).add
    (continuousOn_const.mul (continuousOn_extraProfile ha hab))

/-- The extra trace remainder has the same positive inverse-height form
whether read as a square root or as the fractional power in the paper. -/
theorem extraProfile_eq_inv_rpow_five_halves {y : ℝ} (hy : 0 < y) :
    y⁻¹*Real.sqrt (1/y^3) = (y^((5:ℝ)/2))⁻¹ := by
  rw [sqrt_div_height_cube_eq (by norm_num : (0:ℝ) ≤ 1) hy,Real.sqrt_one,one_mul,
    ← Real.rpow_neg_one y,← Real.rpow_add hy,show (-1:ℝ)+(-(3:ℝ)/2)= -((5:ℝ)/2) by norm_num,
    Real.rpow_neg hy.le]

theorem deformedShiftT2InnerHeightEnvelope_eq (U V R : ℝ) {y : ℝ} (hy : 0 < y) :
    deformedShiftT2InnerHeightEnvelope U V R y =
      U*(y⁻¹)^2+V*y⁻¹+R*(y^((5:ℝ)/2))⁻¹ := by
  simp only [deformedShiftT2InnerHeightEnvelope,deformedShiftT1HeightEnvelope,zero_mul,zero_add,
    extraProfile_eq_inv_rpow_five_halves hy]

private theorem height_mul_extraProfile {y : ℝ} (hy : 0 < y) : y*extraProfile y = rootProfile y := by
  unfold extraProfile
  rw [← mul_assoc,mul_inv_cancel₀ hy.ne',one_mul]

private theorem rootProfile_eq_inv {y : ℝ} (hy : 0 < y) :
    rootProfile y = (y*Real.sqrt y)⁻¹ := by
  unfold rootProfile
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one,
    show y^3=y^2*y by ring,Real.sqrt_mul (sq_nonneg y),Real.sqrt_sq hy.le,one_div]

private theorem integral_rootProfile_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in a..b, rootProfile y) ≤ 2/Real.sqrt a := by
  change (∫ y in a..b, Real.sqrt (1/y^3)) ≤ _
  rw [intervalIntegral_sqrt_div_height_cube (by norm_num : (0:ℝ) ≤ 1) ha hab,Real.sqrt_one,mul_one,
    div_eq_mul_inv]
  have h := inv_nonneg.mpr (Real.sqrt_nonneg b)
  linarith only [h]

/-- The lower inner contour has the logarithmic inverse-square term,
the bounded inverse-height term, and the inverse-square-root edge
from the extra trace remainder. -/
theorem deformedShiftT2_inner_lower_height_balance {ell q U V R : ℝ}
    (hEll : 0 < ell) (hEllQ : ell ≤ q) (hV : 0 ≤ V) (hR : 0 ≤ R) :
    (1/q)*(∫ y in ell..q, y*deformedShiftT2InnerHeightEnvelope U V R y) ≤
      U/q*Real.log (q/ell)+V+2*R/(q*Real.sqrt ell) := by
  have hq := hEll.trans_le hEllQ
  have hCore := deformedShiftT1_lower_height_balance (U:=0) (V:=U) (W:=V) hEll hEllQ le_rfl hV
  have hRest := integral_rootProfile_le hEll hEllQ
  have hCoreI : IntervalIntegrable (fun y => y*deformedShiftT1HeightEnvelope 0 U V y) volume ell q :=
    (continuousOn_id.mul (continuousOn_deformedShiftT1HeightEnvelope hEll hEllQ 0 U V)).intervalIntegrable
  have hRootI : IntervalIntegrable rootProfile volume ell q :=
    (continuousOn_rootProfile hEll hEllQ).intervalIntegrable
  have hEq : (∫ y in ell..q, y*deformedShiftT2InnerHeightEnvelope U V R y) =
      (∫ y in ell..q, y*deformedShiftT1HeightEnvelope 0 U V y)+R*(∫ y in ell..q, rootProfile y) := by
    rw [intervalIntegral.integral_congr
      (g := fun y => y*deformedShiftT1HeightEnvelope 0 U V y+R*rootProfile y) (fun y hy => by
        rw [uIcc_of_le hEllQ] at hy
        change y*(deformedShiftT1HeightEnvelope 0 U V y+R*extraProfile y) =
          y*deformedShiftT1HeightEnvelope 0 U V y+R*rootProfile y
        rw [mul_add,mul_left_comm y R,height_mul_extraProfile (hEll.trans_le hy.1)]),
      intervalIntegral.integral_add hCoreI (hRootI.const_mul R),intervalIntegral.integral_const_mul]
  rw [hEq,mul_add]
  have hCore' : (1/q)*(∫ y in ell..q, y*deformedShiftT1HeightEnvelope 0 U V y) ≤
      U/q*Real.log (q/ell)+V := by simpa only [mul_zero,zero_div,zero_add] using hCore
  have hRest' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRest hR)
    (by positivity : 0 ≤ 1/q)
  refine (add_le_add hCore' hRest').trans_eq ?_
  simp only [div_eq_mul_inv,mul_inv]
  ring

private theorem integral_extraProfile_and_edges_le {ell q h : ℝ}
    (hEll : 0 < ell) (hEllQ : ell ≤ q) (hQh : q ≤ h) :
    (∫ y in q..h, extraProfile y)+q*extraProfile q+h*extraProfile h ≤
      4/(q*Real.sqrt ell) := by
  have hq := hEll.trans_le hEllQ
  have hRootI : IntervalIntegrable rootProfile volume q h :=
    (continuousOn_rootProfile hq hQh).intervalIntegrable
  have hMain : (∫ y in q..h, extraProfile y) ≤ 2/(q*Real.sqrt ell) := by
    calc
      _ ≤ ∫ y in q..h, q⁻¹*rootProfile y :=
        intervalIntegral.integral_mono_on hQh (continuousOn_extraProfile hq hQh).intervalIntegrable
          (hRootI.const_mul _) (fun y hy => mul_le_mul_of_nonneg_right
            (inv_anti₀ hq hy.1) (Real.sqrt_nonneg _))
      _ = q⁻¹*(∫ y in q..h, rootProfile y) := intervalIntegral.integral_const_mul _ _
      _ ≤ q⁻¹*(2/Real.sqrt q) := mul_le_mul_of_nonneg_left (integral_rootProfile_le hq hQh) (by positivity)
      _ ≤ q⁻¹*(2/Real.sqrt ell) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hEll) (Real.sqrt_le_sqrt hEllQ))
        (by positivity)
      _ = _ := by simp only [div_eq_mul_inv,mul_inv]; ring
  have hEdge (y : ℝ) (hy : q ≤ y) : y*extraProfile y ≤ 1/(q*Real.sqrt ell) := by
    have hPos := hq.trans_le hy
    rw [height_mul_extraProfile hPos,rootProfile_eq_inv hPos,one_div]
    exact inv_anti₀ (mul_pos hq (Real.sqrt_pos.mpr hEll))
      (mul_le_mul hy (Real.sqrt_le_sqrt (hEllQ.trans hy)) (Real.sqrt_nonneg _) hPos.le)
  have hQ := hEdge q le_rfl
  have hH := hEdge h hQh
  simp only [div_eq_mul_inv] at hMain hQ hH ⊢
  linarith only [hMain,hQ,hH]

/-- The upper inner contour includes the inverse-height integral and
both edges after horizontal integration by parts. -/
theorem deformedShiftT2_inner_upper_height_balance {ell q h U V R : ℝ}
    (hEll : 0 < ell) (hEllQ : ell ≤ q) (hQh : q ≤ h) (hU : 0 ≤ U) (hR : 0 ≤ R) :
    (∫ y in q..h, deformedShiftT2InnerHeightEnvelope U V R y)+
      q*deformedShiftT2InnerHeightEnvelope U V R q+h*deformedShiftT2InnerHeightEnvelope U V R h ≤
      3*U/q+(Real.log (h/q)+2)*V+4*R/(q*Real.sqrt ell) := by
  have hq := hEll.trans_le hEllQ
  let B := deformedShiftT1HeightEnvelope 0 U V
  have hBase := deformedShiftT1_upper_height_balance (U:=0) (V:=U) (W:=V) hq hQh le_rfl hU
  have hBase' : (∫ y in q..h, B y)+q*B q+h*B h ≤ 3*U/q+(Real.log (h/q)+2)*V := by
    simpa only [B,mul_zero,zero_div,zero_add] using hBase
  have hRest := integral_extraProfile_and_edges_le hEll hEllQ hQh
  have hBInt : IntervalIntegrable B volume q h :=
    (continuousOn_deformedShiftT1HeightEnvelope hq hQh 0 U V).intervalIntegrable
  have hEInt : IntervalIntegrable extraProfile volume q h :=
    (continuousOn_extraProfile hq hQh).intervalIntegrable
  change (∫ y in q..h, B y+R*extraProfile y)+q*(B q+R*extraProfile q)+h*(B h+R*extraProfile h) ≤ _
  rw [intervalIntegral.integral_add hBInt (hEInt.const_mul R),intervalIntegral.integral_const_mul]
  calc
    _ = ((∫ y in q..h, B y)+q*B q+h*B h)+
        R*((∫ y in q..h, extraProfile y)+q*extraProfile q+h*extraProfile h) := by ring
    _ ≤ _ := (add_le_add hBase' (mul_le_mul_of_nonneg_left hRest hR)).trans_eq (by ring)

end LevyProbe
