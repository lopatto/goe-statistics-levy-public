module

public import Gaussian.DeformedShiftT2OuterHeightBalance
public import Gaussian.ShiftInverseHeightIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The three genuine phase replacement terms use a common height balance. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- The native Taylor and reciprocal error profiles at positive height. -/
def deformedShiftT2PhaseHeightProfile (N t A U V D y : ℝ) : ℝ :=
  U*deformedShiftT2OuterHeightEnvelope N t A y+V*(t/(y*(y+t/(2*A))))+D*y⁻¹

theorem continuousOn_deformedShiftT2PhaseHeightProfile {N t A a b : ℝ}
    (hN : 0 < N) (ht : 0 < t) (hA : 0 < A) (ha : 0 < a) (hab : a ≤ b) (U V D : ℝ) :
    ContinuousOn (deformedShiftT2PhaseHeightProfile N t A U V D) [[a,b]] := by
  have hy (y : ℝ) (hy : y ∈ [[a,b]]) : 0 < y := by
    rw [uIcc_of_le hab] at hy
    exact ha.trans_le hy.1
  have hL : ContinuousOn (fun y : ℝ => y+t/(2*A)) [[a,b]] := (continuous_id.add continuous_const).continuousOn
  have hW : ContinuousOn (fun y : ℝ => t/(y*(y+t/(2*A)))) [[a,b]] :=
    continuousOn_const.div (continuousOn_id.mul hL) (fun y hy' =>
      (mul_pos (hy y hy') (by have := hy y hy'; positivity)).ne')
  have hI : ContinuousOn (fun y : ℝ => y⁻¹) [[a,b]] := continuousOn_id.inv₀ (fun y hy' => (hy y hy').ne')
  exact (((continuousOn_deformedShiftT2OuterHeightEnvelope hN ht hA ha hab).const_mul U).add
    (hW.const_mul V)).add (hI.const_mul D)

private theorem t2_phase_ward_height_mul_le {N t A y : ℝ} (hN : 0 < N) (ht : 0 < t) (hA : 0 < A)
    (hy : 0 < y) (hyt : y ≤ t) :
    y*deformedShiftT2OuterHeightEnvelope N t A y ≤ 4*A*Real.sqrt (t/N) := by
  let S := Real.sqrt (t/N)
  let L := y+t/(2*A)
  have hL : 0 < L := by unfold L; positivity
  have hL' : t/(2*A) ≤ L := le_add_of_nonneg_left hy.le
  have hx : y*(t/Real.sqrt (N*y)) = t*(Real.sqrt y/Real.sqrt N) := by
    rw [Real.sqrt_mul hN.le]
    have hY := Real.sq_sqrt hy.le
    field_simp [(Real.sqrt_pos.2 hN).ne',(Real.sqrt_pos.2 hy).ne']
    nlinarith only [hY]
  have hS : Real.sqrt y/Real.sqrt N ≤ S := by
    unfold S
    rw [Real.sqrt_div ht.le]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hyt) (Real.sqrt_nonneg _)
  have hNum : y*(t/Real.sqrt (N*y)+S) ≤ 2*t*S := by
    rw [mul_add,hx]
    exact (add_le_add (mul_le_mul_of_nonneg_left hS ht.le)
      (mul_le_mul_of_nonneg_right hyt (Real.sqrt_nonneg _))).trans_eq (by ring)
  calc
    _ = y*(t/Real.sqrt (N*y)+S)/L := by unfold deformedShiftT2OuterHeightEnvelope; ring
    _ ≤ (2*t*S)/L := div_le_div_of_nonneg_right hNum hL.le
    _ ≤ (2*t*S)/(t/(2*A)) := div_le_div_of_nonneg_left (by positivity) (by positivity) hL'
    _ = _ := by unfold S; field_simp [ht.ne',hA.ne']; ring

private theorem t2_phase_reciprocal_height_balance {t A q h : ℝ}
    (hA : 0 < A) (hq : 0 < q) (hqt : q ≤ t) (hth : t ≤ h) :
    let E (y : ℝ) := t/(y*(y+t/(2*A)))
    (∫ y in q..h,E y)+q*E q+h*E h ≤ 2*A*Real.log (t/q)+2*A+2 := by
  intro E
  have ht := hq.trans_le hqt
  have hh := ht.trans_le hth
  have hqh := hqt.trans hth
  have hL (y : ℝ) (hy : 0 < y) : 0 < y+t/(2*A) := by positivity
  have hEs (y : ℝ) (hy : 0 < y) : y*E y ≤ 2*A := by
    unfold E
    rw [show y*(t/(y*(y+t/(2*A)))) = t/(y+t/(2*A)) by field_simp [hy.ne',(hL y hy).ne'] ]
    exact (div_le_div_of_nonneg_left ht.le (by positivity)
      (le_add_of_nonneg_left hy.le)).trans_eq (by field_simp [ht.ne',hA.ne'])
  have hEl (y : ℝ) (hy : 0 < y) : E y ≤ t*y⁻¹^2 := by
    calc
      _ ≤ t/(y*y) := by
        unfold E
        exact div_le_div_of_nonneg_left ht.le (mul_pos hy hy)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hy.le)
      _ = _ := by field_simp [hy.ne']
  have hCont {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : ContinuousOn E [[a,b]] := by
    unfold E
    refine continuousOn_const.div (continuousOn_id.mul (continuous_id.add continuous_const).continuousOn) ?_
    intro y hy
    rw [uIcc_of_le hab] at hy
    have h := ha.trans_le hy.1
    exact (mul_pos h (hL y h)).ne'
  have hInv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : ContinuousOn (fun y : ℝ => y⁻¹) [[a,b]] := by
    apply continuousOn_id.inv₀
    intro y hy
    rw [uIcc_of_le hab] at hy
    exact (ha.trans_le hy.1).ne'
  have hSmall : (∫ y in q..t,E y) ≤ 2*A*Real.log (t/q) := by
    rw [← integral_inv_of_pos hq ht,← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hqt (hCont hq hqt).intervalIntegrable
      ((hInv hq hqt).const_mul (2*A)).intervalIntegrable ?_
    intro y hy
    have hy₀ := hq.trans_le hy.1
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hy₀).mpr (by simpa only [mul_comm] using hEs y hy₀)
  have hLarge : (∫ y in t..h,E y) ≤ 1 := calc
    _ ≤ ∫ y in t..h,t*y⁻¹^2 := intervalIntegral.integral_mono_on hth
      (hCont ht hth).intervalIntegrable (((hInv ht hth).pow 2).const_mul t).intervalIntegrable
      (fun y hy => hEl y (ht.trans_le hy.1))
    _ = t*(t⁻¹-h⁻¹) := by rw [intervalIntegral.integral_const_mul,integral_inv_height_sq_of_pos ht hh]
    _ ≤ 1 := by
      rw [mul_sub,mul_inv_cancel₀ ht.ne']
      exact sub_le_self _ (by positivity)
  have hEdge : h*E h ≤ 1 := calc
    _ ≤ h*(t*h⁻¹^2) := mul_le_mul_of_nonneg_left (hEl h hh) hh.le
    _ = t/h := by field_simp [hh.ne']
    _ ≤ _ := (div_le_one hh).mpr hth
  rw [← intervalIntegral.integral_add_adjacent_intervals (hCont hq hqt).intervalIntegrable (hCont ht hth).intervalIntegrable]
  linarith only [hSmall,hLarge,hEs q hq,hEdge]

/-- Direct control below the mesoscopic height and holomorphic
integration by parts above it retain one logarithm per phase profile. -/
theorem deformedShiftT2_phase_height_balance {N t A ell q h U V D : ℝ}
    (hN : 0 < N) (hA : 0 < A) (hEll : 0 < ell) (hEllQ : ell ≤ q) (hQt : q ≤ t) (hTh : t ≤ h)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hD : 0 ≤ D) :
    let E := deformedShiftT2PhaseHeightProfile N t A U V D
    (∫ y in ell..q,y*E y)/q+((∫ y in q..h,E y)+q*E q+h*E h) ≤
      U*Real.sqrt (t/N)*(14*A+4+Real.log (h/t))+
        V*(2*A*Real.log (t/q)+4*A+2)+D*(Real.log (h/q)+3) := by
  intro E
  have hq := hEll.trans_le hEllQ
  have ht := hq.trans_le hQt
  have hqh := hQt.trans hTh
  have hh := ht.trans_le hTh
  let S := Real.sqrt (t/N)
  let Vp (y : ℝ) := t/(y*(y+t/(2*A)))
  let F := deformedShiftT2OuterHeightEnvelope N t A
  let C := U*(4*A*S)+V*(2*A)+D
  have hLow : (∫ y in ell..q,y*E y)/q ≤ C := by
    apply (div_le_iff₀ hq).2
    calc
      _ ≤ ∫ _ in ell..q,C := intervalIntegral.integral_mono_on hEllQ
        (continuousOn_id.mul (continuousOn_deformedShiftT2PhaseHeightProfile hN ht hA hEll hEllQ U V D)).intervalIntegrable
        intervalIntegrable_const (fun y hy => by
          have hy₀ := hEll.trans_le hy.1
          have hT : y*Vp y ≤ 2*A := by
            unfold Vp
            have hL : 0 < y+t/(2*A) := by positivity
            rw [show y*(t/(y*(y+t/(2*A)))) = t/(y+t/(2*A)) by field_simp [hy₀.ne',hL.ne'] ]
            exact (div_le_div_of_nonneg_left ht.le (by positivity)
              (le_add_of_nonneg_left hy₀.le)).trans_eq (by field_simp [ht.ne',hA.ne'])
          have hF := t2_phase_ward_height_mul_le hN ht hA hy₀ (hy.2.trans hQt)
          have hY : y*y⁻¹ = 1 := mul_inv_cancel₀ hy₀.ne'
          change y*(U*F y+V*Vp y+D*y⁻¹) ≤ U*(4*A*S)+V*(2*A)+D
          calc
            _ = U*(y*F y)+V*(y*Vp y)+D*(y*y⁻¹) := by ring
            _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hF hU)
              (mul_le_mul_of_nonneg_left hT hV)) (by rw [hY,mul_one]))
      _ = (q-ell)*C := by rw [intervalIntegral.integral_const,smul_eq_mul]
      _ ≤ C*q := (mul_le_mul_of_nonneg_right (sub_le_self q hEll.le) (by unfold C S; positivity)).trans_eq (mul_comm _ _)
  have hF : IntervalIntegrable F volume q h :=
    (continuousOn_deformedShiftT2OuterHeightEnvelope hN ht hA hq hqh).intervalIntegrable
  have hPos (y : ℝ) (hy : y ∈ [[q,h]]) : 0 < y := by
    rw [uIcc_of_le hqh] at hy
    exact hq.trans_le hy.1
  have hV' : IntervalIntegrable Vp volume q h := by
    apply ContinuousOn.intervalIntegrable
    unfold Vp
    exact continuousOn_const.div (continuousOn_id.mul (continuous_id.add continuous_const).continuousOn)
      (fun y hy => (mul_pos (hPos y hy) (by have := hPos y hy; positivity)).ne')
  have hInv : IntervalIntegrable (fun y : ℝ => y⁻¹) volume q h :=
    (continuousOn_id.inv₀ fun y hy => (hPos y hy).ne').intervalIntegrable
  have hArea : (∫ y in q..h,E y)+q*E q+h*E h =
      U*((∫ y in q..h,F y)+q*F q+h*F h)+
      V*((∫ y in q..h,Vp y)+q*Vp q+h*Vp h)+
      D*((∫ y in q..h,y⁻¹)+q*q⁻¹+h*h⁻¹) := by
    unfold E deformedShiftT2PhaseHeightProfile
    change (∫ y in q..h,(U*F y+V*Vp y)+D*y⁻¹)+q*((U*F q+V*Vp q)+D*q⁻¹)+h*((U*F h+V*Vp h)+D*h⁻¹) = _
    rw [intervalIntegral.integral_add ((hF.const_mul U).add (hV'.const_mul V)) (hInv.const_mul D),
      intervalIntegral.integral_add (hF.const_mul U) (hV'.const_mul V)]
    simp only [intervalIntegral.integral_const_mul]
    ring
  have hFbound := deformedShiftT2_outer_height_balance hN ht hA hq hQt hTh
  have hVbound := t2_phase_reciprocal_height_balance hA hq hQt hTh
  have hDbound : (∫ y in q..h,y⁻¹)+q*q⁻¹+h*h⁻¹ = Real.log (h/q)+2 := by
    rw [integral_inv_of_pos hq hh,mul_inv_cancel₀ hq.ne',mul_inv_cancel₀ hh.ne']
    ring
  rw [hArea,hDbound]
  refine (add_le_add hLow (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hFbound hU)
    (mul_le_mul_of_nonneg_left hVbound hV)) le_rfl)).trans_eq ?_
  unfold C S
  ring

end LevyProbe
