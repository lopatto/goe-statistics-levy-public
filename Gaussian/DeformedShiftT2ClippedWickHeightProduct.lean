module

public import Gaussian.DeformedShiftT2ClippedOuterHeight
public import Gaussian.DeformedShiftT2ClippedWickProduct
public import Gaussian.DeformedShiftT2ClippedWickPower
public import Gaussian.DeformedShiftT2PairedHeightComposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual product profile for the clipped two-height Wick error. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- The outer Ward factor times the two measured clipped inner losses. -/
def deformedShiftT2ClippedWickHeightProduct (N t A r b K a v : ℝ) : ℝ :=
  (4*A/(b/2))*(200*(K+3)^2/N)*deformedShiftT2ClippedOuterEnvelope t A a*
    (deformedShiftT2ClippedDerivativeEnvelope t A r v+deformedShiftT2ClippedValueEnvelope N t A r b⁻¹ v)

theorem deformedShiftT2ClippedWickHeightProduct_nonneg
    {N t A r b K a v : ℝ} (hN : 0 < N) (ht : 0 < t) (hA : 0 < A) (hr : 0 < r) (hb : 0 < b)
    (ha : 0 < a) (hv : 0 < v) : 0 ≤ deformedShiftT2ClippedWickHeightProduct N t A r b K a v := by
  unfold deformedShiftT2ClippedWickHeightProduct deformedShiftT2ClippedOuterEnvelope
    deformedShiftT2ClippedDerivativeEnvelope deformedShiftT2ClippedValueEnvelope
  have hMin : 0 ≤ min (v/2) (r/4) := le_min (by positivity) (by positivity)
  positivity

/-- Both height parameters vary continuously up to the sides of the
retained rectangle. -/
theorem continuousOn_deformedShiftT2ClippedWickHeightProduct
    {N t A r b K ell h : ℝ} (hN : 0 < N) (ht : 0 < t) (hA : 0 < A) (hr : 0 < r)
    (hEll : 0 < ell) (hEllh : ell ≤ h) :
    ContinuousOn (fun p : ℝ × ℝ => deformedShiftT2ClippedWickHeightProduct N t A r b K p.1 p.2)
      (Icc ell h ×ˢ Icc ell h) := by
  have hO := continuousOn_deformedShiftT2ClippedOuterEnvelope ht hA hEll hEllh
  have hD := continuousOn_deformedShiftT2ClippedDerivativeEnvelope ht hA hr hEll hEllh
  have hV := continuousOn_deformedShiftT2ClippedValueEnvelope hN ht hA hr hEll hEllh b⁻¹
  rw [uIcc_of_le hEllh] at hO hD hV
  have h₁ := hO.comp continuous_fst.continuousOn (fun p (hp : p ∈ Icc ell h ×ˢ Icc ell h) => hp.1)
  have h₂ := (hD.add hV).comp continuous_snd.continuousOn (fun p (hp : p ∈ Icc ell h ×ˢ Icc ell h) => hp.2)
  exact (h₁.const_mul ((4*A/(b/2))*(200*(K+3)^2/N))).mul h₂

/-- Applying the two height integrals to the separable envelope gives
the product of the already balanced one-height costs. -/
theorem deformedShiftT2ClippedWick_nested_height_eq
    {N t A r b K B ell q h : ℝ} (hN : 0 < N) (ht : 0 < t) (hA : 0 < A) (hr : 0 < r)
    (hEll : 0 < ell) (hEllQ : ell ≤ q) (hQh : q ≤ h) :
    let J := deformedShiftT2PairedHeightBudget B ell q h
    let E := deformedShiftT2ClippedWickHeightProduct N t A r b K
    J (fun a => J (E a)) = (4*A/(b/2))*(200*(K+3)^2/N)*
      (J (deformedShiftT2ClippedOuterEnvelope t A)*
        J (fun v => deformedShiftT2ClippedDerivativeEnvelope t A r v+
          deformedShiftT2ClippedValueEnvelope N t A r b⁻¹ v)) := by
  intro J E
  let O := deformedShiftT2ClippedOuterEnvelope t A
  let I (v : ℝ) := deformedShiftT2ClippedDerivativeEnvelope t A r v+
    deformedShiftT2ClippedValueEnvelope N t A r b⁻¹ v
  let C := (4*A/(b/2))*(200*(K+3)^2/N)
  have hEllh := hEllQ.trans hQh
  have hO := continuousOn_deformedShiftT2ClippedOuterEnvelope ht hA hEll hEllh
  have hI := (continuousOn_deformedShiftT2ClippedDerivativeEnvelope ht hA hr hEll hEllh).add
    (continuousOn_deformedShiftT2ClippedValueEnvelope hN ht hA hr hEll hEllh b⁻¹)
  rw [uIcc_of_le hEllh] at hO hI
  have hInner (a : ℝ) : J (E a) = (C*O a)*J I :=
    deformedShiftT2PairedHeightBudget_const_mul hEllQ hQh hI
  have hOuter : J (fun a => (C*J I)*O a) = (C*J I)*J O :=
    deformedShiftT2PairedHeightBudget_const_mul hEllQ hQh hO
  change J (fun a => J (E a)) = C*(J O*J I)
  rw [show (fun a => J (E a)) = fun a => (C*J I)*O a by
    funext a
    rw [hInner]
    ring, hOuter]
  ring

/-- The iterated height cost is a continuous function of the outer
height. Only the original positive clipped Ward profile varies. -/
theorem continuousOn_deformedShiftT2ClippedWick_inner_height
    {N t A r b K B ell q h : ℝ} (hN : 0 < N) (ht : 0 < t) (hA : 0 < A) (hr : 0 < r)
    (hEll : 0 < ell) (hEllQ : ell ≤ q) (hQh : q ≤ h) :
    let J := deformedShiftT2PairedHeightBudget B ell q h
    let E := deformedShiftT2ClippedWickHeightProduct N t A r b K
    ContinuousOn (fun a => J (E a)) (Icc ell h) := by
  intro J E
  let I (v : ℝ) := deformedShiftT2ClippedDerivativeEnvelope t A r v+
    deformedShiftT2ClippedValueEnvelope N t A r b⁻¹ v
  let O := deformedShiftT2ClippedOuterEnvelope t A
  let C := (4*A/(b/2))*(200*(K+3)^2/N)
  have hEllh := hEllQ.trans hQh
  have hO := continuousOn_deformedShiftT2ClippedOuterEnvelope ht hA hEll hEllh
  have hI := (continuousOn_deformedShiftT2ClippedDerivativeEnvelope ht hA hr hEll hEllh).add
    (continuousOn_deformedShiftT2ClippedValueEnvelope hN ht hA hr hEll hEllh b⁻¹)
  rw [uIcc_of_le hEllh] at hO hI
  have hInner (a : ℝ) : J (E a) = (C*O a)*J I :=
    deformedShiftT2PairedHeightBudget_const_mul hEllQ hQh hI
  simp only [hInner]
  exact (hO.const_mul C).mul continuousOn_const

/-- Both contour signs in each variable cost a factor four. The exact
measured native product still has a positive power gain. -/
theorem exists_deformedShiftT2ClippedWick_nested_height_power
    {A b B K₀ δ σ ω₁ : ℝ} (hA : 0 < A) (hb : 0 < b) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hRate : 2*δ+σ < ω₁) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ {N t r K s ell q h : ℝ},
      1 ≤ N → 0 < r → t ≤ r^2 → 0 ≤ K → K ≤ K₀*N^δ → |s| ≤ N^σ →
      N⁻¹ ≤ ell → ell ≤ q → q ≤ t → t ≤ h → h ≤ 1 → N^(ω₁-1) ≤ q →
      let J := deformedShiftT2PairedHeightBudget B ell q h
      let E := deformedShiftT2ClippedWickHeightProduct N t A r b K
      4 * |s| * J (fun a => J (E a)) ≤ C*N^(-c) := by
  let d := (ω₁-2*δ-σ)/4
  let C := (4*(4*A/(b/2)))*(200*(4*A+2)*deformedShiftT2ClippedInnerConstant A b⁻¹*B^2)*
    ((K₀+3)^2*(2+1/d)^2)
  have hd : 0 < d := by unfold d; linarith only [hRate]
  have hC : 0 ≤ C := by unfold C deformedShiftT2ClippedInnerConstant; positivity
  refine ⟨C+1,by positivity,2*d,by positivity,?_⟩
  intro N t r K s ell q h hN₁ hr htr hK₀ hK hs hEllN hEllQ hQt hTh hH hQlo J E
  have hN := zero_lt_one.trans_le hN₁
  have hEll := (inv_pos.mpr hN).trans_le hEllN
  have hq := hEll.trans_le hEllQ
  have ht := hq.trans_le hQt
  have hQh := hQt.trans hTh
  have hEllh := hEllQ.trans hQh
  have hNEll : 1 ≤ N*ell := by
    rw [← mul_inv_cancel₀ hN.ne']
    exact mul_le_mul_of_nonneg_left hEllN hN.le
  let O := deformedShiftT2ClippedOuterEnvelope t A
  let P := deformedShiftT2ClippedDerivativeEnvelope t A r
  let V := deformedShiftT2ClippedValueEnvelope N t A r b⁻¹
  let I (v : ℝ) := P v+V v
  have hPC := continuousOn_deformedShiftT2ClippedDerivativeEnvelope ht hA hr hEll hEllh
  have hVC := continuousOn_deformedShiftT2ClippedValueEnvelope hN ht hA hr hEll hEllh b⁻¹
  rw [uIcc_of_le hEllh] at hPC hVC
  have hI (v : ℝ) (hv : 0 < v) : 0 ≤ I v := by
    unfold I P V deformedShiftT2ClippedDerivativeEnvelope deformedShiftT2ClippedValueEnvelope
    have hh : 0 ≤ min (v/2) (r/4) := le_min (by positivity) (by positivity)
    positivity
  have hJ₀ : 0 ≤ J I := by
    have h₁ : 0 ≤ ∫ v in ell..q,v*I v := intervalIntegral.integral_nonneg hEllQ
      (fun v hv => mul_nonneg (hEll.trans_le hv.1).le (hI v (hEll.trans_le hv.1)))
    have h₂ : 0 ≤ ∫ v in q..h,I v := intervalIntegral.integral_nonneg hQh (fun v hv => hI v (hq.trans_le hv.1))
    unfold J deformedShiftT2PairedHeightBudget
    exact add_nonneg (add_nonneg (mul_nonneg (div_nonneg hB hq.le) h₁) (mul_nonneg hB h₂))
      (mul_nonneg hB (add_nonneg (mul_nonneg hq.le (hI q hq)) (mul_nonneg (hq.trans_le hQh).le (hI h (hq.trans_le hQh)))))
  have hO₁ := deformedShiftT2ClippedOuter_paired_height_le hA hEll hEllQ hQt hTh hB
  have hP₁ := deformedShiftT2ClippedDerivative_paired_height_le ht hA hr htr hEll hEllQ hQh (hQh.trans hH) hB
  have hV₁ := deformedShiftT2ClippedValue_paired_height_le hN ht (hTh.trans hH) hA hr htr
    (inv_nonneg.mpr hb.le) hEll hEllQ hQh hB
  have hI₁ := add_le_add hP₁ hV₁
  have hJI : J I = J P+J V := by
    simpa only [one_mul] using (deformedShiftT2PairedHeightBudget_linear_continuous (B:=B)
      (c:=1) (d:=1) hEllQ hQh hPC hVC)
  rw [← hJI] at hI₁
  have hProduct := deformedShiftT2ClippedWick_product_height_le (K:=K) (s:=s)
    hN hA (inv_nonneg.mpr hb.le) hEll hEllQ hQt hTh hNEll hB hJ₀ hO₁ hI₁
  have hPower := deformedShiftT2ClippedWick_power_le hN₁ hK₀ hδ hK hs hRate hEllN hEllQ hQt hTh hH hQlo
  change ((K+3)^2*|s|/(N*q))*(1+Real.log (t/q))*(1+Real.log (h/ell)) ≤
    (K₀+3)^2*(2+1/d)^2*N^(-2*d) at hPower
  have hSeparate : J (fun a => J (E a)) = (4*A/(b/2))*(200*(K+3)^2/N)*(J O*J I) :=
    deformedShiftT2ClippedWick_nested_height_eq hN ht hA hr hEll hEllQ hQh
  calc
    _ = (4*(4*A/(b/2)))*((200*(K+3)^2*|s|/N)*(J O*J I)) := by
      rw [hSeparate]
      ring
    _ ≤ (4*(4*A/(b/2)))*((200*(4*A+2)*deformedShiftT2ClippedInnerConstant A b⁻¹*B^2)*
        ((K+3)^2*|s|/(N*q)*(1+Real.log (t/q))*(1+Real.log (h/ell)))) :=
      mul_le_mul_of_nonneg_left hProduct (by positivity)
    _ ≤ (4*(4*A/(b/2)))*((200*(4*A+2)*deformedShiftT2ClippedInnerConstant A b⁻¹*B^2)*
        ((K₀+3)^2*(2+1/d)^2*N^(-2*d))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPower (by unfold deformedShiftT2ClippedInnerConstant; positivity))
        (by positivity)
    _ = C*N^(-(2*d)) := by unfold C; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end LevyProbe
