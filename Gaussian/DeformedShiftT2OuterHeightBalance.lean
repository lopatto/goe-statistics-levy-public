module

public import Gaussian.ShiftDeletionHeightIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The outer T2 contour is integrable at the Schur time scale. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- The outer Ward envelope divided by the lower Schur scale. -/
def deformedShiftT2OuterHeightEnvelope (N t A y : ℝ) : ℝ :=
  (t/Real.sqrt (N*y)+Real.sqrt (t/N))/(y+t/(2*A))

theorem continuousOn_deformedShiftT2OuterHeightEnvelope {N t A a b : ℝ}
    (hN : 0 < N) (ht : 0 < t) (hA : 0 < A) (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (deformedShiftT2OuterHeightEnvelope N t A) [[a,b]] := by
  have hPos (y : ℝ) (hy : y ∈ [[a,b]]) : 0 < y := by
    rw [uIcc_of_le hab] at hy
    exact ha.trans_le hy.1
  have hS : Continuous (fun y : ℝ => Real.sqrt (N*y)) :=
    Real.continuous_sqrt.comp (continuous_const.mul continuous_id)
  unfold deformedShiftT2OuterHeightEnvelope
  apply ((continuousOn_const.div hS.continuousOn _).add continuousOn_const).div
    (continuousOn_id.add continuousOn_const)
  · intro y hy
    exact (add_pos (hPos y hy) (by positivity : 0 < t/(2*A))).ne'
  · intro y hy
    exact (Real.sqrt_pos.mpr (mul_pos hN (hPos y hy))).ne'

private theorem rootProfile_height_eq_inv_sqrt {y : ℝ} (hy : 0 < y) :
    y*Real.sqrt (1/y^3) = (Real.sqrt y)⁻¹ := by
  rw [height_mul_sqrt_div_height_cube_eq (by norm_num : (0:ℝ) ≤ 1) hy,Real.sqrt_one,one_mul,
    show -(1:ℝ)/2 = -((1:ℝ)/2) by ring, Real.rpow_neg hy.le, ← Real.sqrt_eq_rpow]

private theorem intervalIntegral_inv_sqrt_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in a..b, (Real.sqrt y)⁻¹) = 2*(Real.sqrt b-Real.sqrt a) := by
  rw [intervalIntegral.integral_congr (g := fun y => y*Real.sqrt (1/y^3)) (fun y hy => by
    rw [uIcc_of_le hab] at hy
    exact (rootProfile_height_eq_inv_sqrt (ha.trans_le hy.1)).symm),
    intervalIntegral_height_mul_sqrt_div_height_cube (by norm_num : (0:ℝ) ≤ 1) ha hab,
    Real.sqrt_one,mul_one]

/-- The two height ranges and both horizontal edges cost one logarithm
times the natural outer Ward scale. -/
theorem deformedShiftT2_outer_height_balance {N t A ell h : ℝ}
    (hN : 0 < N) (ht : 0 < t) (hA : 0 < A) (hEll : 0 < ell) (hEllT : ell ≤ t) (hTh : t ≤ h) :
    let E := deformedShiftT2OuterHeightEnvelope N t A
    (∫ y in ell..h, E y)+ell*E ell+h*E h ≤
      Real.sqrt (t/N)*(10*A+4+Real.log (h/t)) := by
  intro E
  have hh := ht.trans_le hTh
  let S := Real.sqrt (t/N)
  let D := Real.sqrt N
  let L (y : ℝ) := y+t/(2*A)
  have hD : 0 < D := Real.sqrt_pos.mpr hN
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hSForm : S = Real.sqrt t/D := Real.sqrt_div ht.le _
  have hBase (y : ℝ) (hy : 0 < y) : E y = (t/D*(Real.sqrt y)⁻¹+S)/L y := by
    unfold E deformedShiftT2OuterHeightEnvelope L S D
    rw [Real.sqrt_mul hN.le,div_mul_eq_div_div,div_eq_mul_inv (t/Real.sqrt N)]
  let H₀ (y : ℝ) := 2*A*(D⁻¹*(Real.sqrt y)⁻¹+S/t)
  let H₁ (y : ℝ) := (t/D)*Real.sqrt (1/y^3)+S*y⁻¹
  have hSmall (y : ℝ) (hy : 0 < y) : E y ≤ H₀ y := by
    rw [hBase y hy]
    have hPos : 0 < t/(2*A) := by positivity
    have hLe : t/(2*A) ≤ L y := le_add_of_nonneg_left hy.le
    refine ((div_le_div_of_nonneg_left (by positivity) hPos hLe)).trans_eq ?_
    unfold H₀
    field_simp [ht.ne',hA.ne']
  have hLarge (y : ℝ) (hy : 0 < y) : E y ≤ H₁ y := by
    rw [hBase y hy]
    have hLe : y ≤ L y := le_add_of_nonneg_right (by positivity)
    refine ((div_le_div_of_nonneg_left (by positivity) hy hLe)).trans_eq ?_
    unfold H₁
    rw [← rootProfile_height_eq_inv_sqrt hy]
    field_simp [hy.ne']
  have hCont₀ : ContinuousOn H₀ [[ell,t]] := by
    have hSqrt : ContinuousOn (fun y : ℝ => (Real.sqrt y)⁻¹) [[ell,t]] :=
      Real.continuous_sqrt.continuousOn.inv₀ fun y hy => by
        rw [uIcc_of_le hEllT] at hy
        exact (Real.sqrt_pos.mpr (hEll.trans_le hy.1)).ne'
    exact continuousOn_const.mul ((continuousOn_const.mul hSqrt).add continuousOn_const)
  have hCont₁ : ContinuousOn H₁ [[t,h]] := by
    have hPos (y : ℝ) (hy : y ∈ [[t,h]]) : 0 < y := by
      rw [uIcc_of_le hTh] at hy
      exact ht.trans_le hy.1
    have hSqrt : ContinuousOn (fun y : ℝ => Real.sqrt (1/y^3)) [[t,h]] :=
      Real.continuous_sqrt.comp_continuousOn (continuousOn_const.div (continuousOn_id.pow 3)
        (fun y hy => pow_ne_zero _ (hPos y hy).ne'))
    exact (continuousOn_const.mul hSqrt).add (continuousOn_const.mul
      (continuousOn_id.inv₀ fun y hy => (hPos y hy).ne'))
  have hE₀ : IntervalIntegrable E volume ell t :=
    (continuousOn_deformedShiftT2OuterHeightEnvelope hN ht hA hEll hEllT).intervalIntegrable
  have hE₁ : IntervalIntegrable E volume t h :=
    (continuousOn_deformedShiftT2OuterHeightEnvelope hN ht hA ht hTh).intervalIntegrable
  have hLow : (∫ y in ell..t, E y) ≤ 6*A*S := by
    refine (intervalIntegral.integral_mono_on hEllT hE₀ hCont₀.intervalIntegrable
      (fun y hy => hSmall y (hEll.trans_le hy.1))).trans ?_
    have hContInv : ContinuousOn (fun y : ℝ => (Real.sqrt y)⁻¹) [[ell,t]] :=
      Real.continuous_sqrt.continuousOn.inv₀ fun y hy => by
        rw [uIcc_of_le hEllT] at hy
        exact (Real.sqrt_pos.mpr (hEll.trans_le hy.1)).ne'
    have hConst : IntervalIntegrable (fun _ : ℝ => S/t) volume ell t := intervalIntegrable_const
    unfold H₀
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hContInv.intervalIntegrable.const_mul D⁻¹) hConst,
      intervalIntegral.integral_const_mul,intervalIntegral_inv_sqrt_pos hEll hEllT,
      intervalIntegral.integral_const,smul_eq_mul]
    have h₀ : 0 ≤ D⁻¹*Real.sqrt ell := by positivity
    have h₁ : 0 ≤ ell*(S/t) := by positivity
    have h₂ : D⁻¹*Real.sqrt t = S := by rw [hSForm,div_eq_mul_inv,mul_comm]
    have h₃ : t*(S/t) = S := by field_simp [ht.ne']
    have hSum : D⁻¹*(2*(Real.sqrt t-Real.sqrt ell))+(t-ell)*(S/t) ≤ 3*S := by
      nlinarith only [h₀,h₁,h₂,h₃]
    exact (mul_le_mul_of_nonneg_left hSum (by positivity : 0 ≤ 2*A)).trans_eq (by ring)
  have hQuot : (t/D)*(Real.sqrt t)⁻¹ = S := by
    rw [hSForm]
    field_simp [hD.ne',(Real.sqrt_pos.mpr ht).ne']
    nlinarith only [Real.sq_sqrt ht.le]
  have hHigh : (∫ y in t..h, E y) ≤ S*(2+Real.log (h/t)) := by
    refine (intervalIntegral.integral_mono_on hTh hE₁ hCont₁.intervalIntegrable
      (fun y hy => hLarge y (ht.trans_le hy.1))).trans ?_
    have hPos (y : ℝ) (hy : y ∈ [[t,h]]) : 0 < y := by
      rw [uIcc_of_le hTh] at hy
      exact ht.trans_le hy.1
    have hRoot : ContinuousOn (fun y : ℝ => Real.sqrt (1/y^3)) [[t,h]] :=
      Real.continuous_sqrt.comp_continuousOn (continuousOn_const.div (continuousOn_id.pow 3)
        (fun y hy => pow_ne_zero _ (hPos y hy).ne'))
    have hInv : ContinuousOn (fun y : ℝ => y⁻¹) [[t,h]] := continuousOn_id.inv₀
      (fun y hy => (hPos y hy).ne')
    unfold H₁
    rw [intervalIntegral.integral_add (hRoot.intervalIntegrable.const_mul _) (hInv.intervalIntegrable.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral_sqrt_div_height_cube (by norm_num : (0:ℝ) ≤ 1) ht hTh,
      Real.sqrt_one,mul_one,integral_inv_of_pos ht hh]
    have h := mul_nonneg (by positivity : 0 ≤ t/D) (inv_nonneg.mpr (Real.sqrt_nonneg h))
    nlinarith only [h,hQuot]
  have hEdge₀ : ell*E ell ≤ 4*A*S := by
    refine (mul_le_mul_of_nonneg_left (hSmall ell hEll) hEll.le).trans ?_
    have hRoot : ell*(Real.sqrt ell)⁻¹ = Real.sqrt ell := by
      field_simp [(Real.sqrt_pos.mpr hEll).ne']
      rw [Real.sq_sqrt hEll.le]
    have hCut : ell*D⁻¹*(Real.sqrt ell)⁻¹ ≤ S := by
      rw [mul_right_comm, hRoot, hSForm,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hEllT) (inv_nonneg.mpr hD.le)
    have hWeight : ell*(S/t) ≤ S := (mul_le_mul_of_nonneg_right hEllT (by positivity)).trans_eq
      (by field_simp [ht.ne'])
    unfold H₀
    calc
      _ = (2*A)*(ell*D⁻¹*(Real.sqrt ell)⁻¹+ell*(S/t)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add hCut hWeight) (by positivity : 0 ≤ 2*A)).trans_eq (by ring)
  have hEdge₁ : h*E h ≤ 2*S := by
    refine (mul_le_mul_of_nonneg_left (hLarge h hh) hh.le).trans ?_
    have hSqrt : (t/D)*(Real.sqrt h)⁻¹ ≤ S := by
      rw [← hQuot]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (Real.sqrt_pos.mpr ht) (Real.sqrt_le_sqrt hTh)) (by positivity)
    unfold H₁
    rw [mul_add,mul_left_comm h (t/D),rootProfile_height_eq_inv_sqrt hh,mul_left_comm h S,
      mul_inv_cancel₀ hh.ne',mul_one]
    exact (add_le_add hSqrt le_rfl).trans_eq (by ring)
  rw [← intervalIntegral.integral_add_adjacent_intervals hE₀ hE₁]
  change (∫ y in ell..t, E y)+(∫ y in t..h, E y)+ell*E ell+h*E h ≤ S*(10*A+4+Real.log (h/t))
  nlinarith only [hLow,hHigh,hEdge₀,hEdge₁]

end LevyProbe
