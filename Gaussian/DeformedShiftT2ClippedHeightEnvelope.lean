module

public import Gaussian.DeformedShiftT2InnerHeightBalance

/-! A clipped inner Cauchy radius keeps the exact Wick remainders
within the three already-integrated positive height profiles. -/

@[expose] public section
noncomputable section

open Set
open scoped Interval

namespace LevyProbe

/-- Differentiated inner trace replacement with a clipped Cauchy disk. -/
def deformedShiftT2ClippedDerivativeEnvelope (t A r y : ℝ) : ℝ :=
  t^2/((y+t/(2*A))*(min (y/2) (r/4))^2)

/-- Undifferentiated replacement, including the native trace-square error. -/
def deformedShiftT2ClippedValueEnvelope (N t A r b₀ y : ℝ) : ℝ :=
  t^2/((y+t/(2*A))^2*min (y/2) (r/4))*(b₀+7*t/Real.sqrt (N*y^3))

private theorem continuousOn_deformedShiftT2Clipped_denominators
    {t A r a b : ℝ} (ht : 0 < t) (hA : 0 < A) (hr : 0 < r) (ha : 0 < a) (hab : a ≤ b) :
    let L := fun (y : ℝ) => y+t/(2*A)
    let R := fun (y : ℝ) => min (y/2) (r/4)
    ContinuousOn L [[a,b]] ∧ ContinuousOn R [[a,b]] ∧
      ∀ y ∈ [[a,b]], 0 < L y ∧ 0 < R y := by
  intro L R
  refine ⟨(continuous_id.add continuous_const).continuousOn,
    ((continuous_id.div_const 2).min continuous_const).continuousOn,?_⟩
  intro y hy
  rw [uIcc_of_le hab] at hy
  have hy' := ha.trans_le hy.1
  exact ⟨by unfold L; positivity,by unfold R; exact lt_min (by positivity) (by positivity)⟩

theorem continuousOn_deformedShiftT2ClippedDerivativeEnvelope
    {t A r a b : ℝ} (ht : 0 < t) (hA : 0 < A) (hr : 0 < r) (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (deformedShiftT2ClippedDerivativeEnvelope t A r) [[a,b]] := by
  obtain ⟨hL,hR,hPos⟩ := continuousOn_deformedShiftT2Clipped_denominators ht hA hr ha hab
  exact continuousOn_const.div (hL.mul (hR.pow 2))
    (fun y hy => mul_ne_zero (hPos y hy).1.ne' (pow_ne_zero _ (hPos y hy).2.ne'))

theorem continuousOn_deformedShiftT2ClippedValueEnvelope
    {N t A r a b : ℝ} (hN : 0 < N) (ht : 0 < t) (hA : 0 < A) (hr : 0 < r)
    (ha : 0 < a) (hab : a ≤ b) (b₀ : ℝ) :
    ContinuousOn (deformedShiftT2ClippedValueEnvelope N t A r b₀) [[a,b]] := by
  obtain ⟨hL,hR,hPos⟩ := continuousOn_deformedShiftT2Clipped_denominators ht hA hr ha hab
  have hRoot : ContinuousOn (fun y : ℝ => Real.sqrt (N*y^3)) [[a,b]] :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul (continuousOn_id.pow 3))
  have hRootPos (y : ℝ) (hy : y ∈ [[a,b]]) : 0 < Real.sqrt (N*y^3) := by
    rw [uIcc_of_le hab] at hy
    have hy' := ha.trans_le hy.1
    positivity
  exact (continuousOn_const.div ((hL.pow 2).mul hR)
    (fun y hy => mul_ne_zero (pow_ne_zero _ (hPos y hy).1.ne') (hPos y hy).2.ne')).mul
    (continuousOn_const.add (continuousOn_const.div hRoot (fun y hy => (hRootPos y hy).ne')))

theorem deformedShiftT2ClippedDerivativeEnvelope_le
    {t A r y : ℝ} (ht : 0 < t) (hA : 0 < A) (hr : 0 < r) (hy : 0 < y) (htr : t ≤ r^2) :
    deformedShiftT2ClippedDerivativeEnvelope t A r y ≤
      deformedShiftT2InnerHeightEnvelope (8*A*t) (16*t) 0 y := by
  let L := y+t/(2*A)
  let R := min (y/2) (r/4)
  have hL : 0 < L := by unfold L; positivity
  have hL₁ : y ≤ L := le_add_of_nonneg_right (by positivity)
  have hL₂ : t/(2*A) ≤ L := le_add_of_nonneg_left hy.le
  change t^2/(L*R^2) ≤ _
  rw [deformedShiftT2InnerHeightEnvelope_eq _ _ _ hy,zero_mul,add_zero]
  by_cases hClip : y/2 ≤ r/4
  · unfold R
    rw [min_eq_left hClip]
    calc
      _ ≤ t^2/((t/(2*A))*(y/2)^2) := div_le_div_of_nonneg_left (sq_nonneg t)
        (by positivity) (mul_le_mul_of_nonneg_right hL₂ (sq_nonneg _))
      _ = (8*A*t)*(y⁻¹)^2 := by
        field_simp [ht.ne',hA.ne',hy.ne']
        norm_num
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hFar : r/4 ≤ y/2 := le_of_not_ge hClip
    unfold R
    rw [min_eq_right hFar]
    calc
      _ ≤ t^2/(y*(r/4)^2) := div_le_div_of_nonneg_left (sq_nonneg t)
        (by positivity) (mul_le_mul_of_nonneg_right hL₁ (sq_nonneg _))
      _ ≤ 16*t*y⁻¹ := by
        rw [← div_eq_mul_inv]
        apply (div_le_div_iff₀ (by positivity : 0 < y*(r/4)^2) hy).mpr
        have h := mul_le_mul_of_nonneg_right htr (mul_nonneg ht.le hy.le)
        nlinarith only [h]
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem deformedShiftT2ClippedValueEnvelope_le
    {N t A r b₀ y : ℝ} (hN : 0 < N) (ht : 0 < t) (ht₁ : t ≤ 1) (hA : 0 < A)
    (hr : 0 < r) (hB : 0 ≤ b₀) (hy : 0 < y) (htr : t ≤ r^2) :
    deformedShiftT2ClippedValueEnvelope N t A r b₀ y ≤
      deformedShiftT2InnerHeightEnvelope 0 (8*(A^2+1)*b₀) (56*(A^2+1)*(t/Real.sqrt N)) y := by
  let L := y+t/(2*A)
  let R := min (y/2) (r/4)
  have hL : 0 < L := by unfold L; positivity
  have hL₁ : y ≤ L := le_add_of_nonneg_right (by positivity)
  have hL₂ : t/(2*A) ≤ L := le_add_of_nonneg_left hy.le
  have hFactor : t^2/(L^2*R) ≤ 8*(A^2+1)*y⁻¹ := by
    by_cases hClip : y/2 ≤ r/4
    · unfold R
      rw [min_eq_left hClip]
      calc
        _ ≤ t^2/((t/(2*A))^2*(y/2)) := div_le_div_of_nonneg_left (sq_nonneg t)
          (by positivity) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hL₂ 2) (by positivity))
        _ = 8*A^2*y⁻¹ := by
          field_simp [ht.ne',hA.ne',hy.ne']
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg A]) (inv_nonneg.mpr hy.le)
    · have hFar : r/4 ≤ y/2 := le_of_not_ge hClip
      have ht₂ : t^2 ≤ r^2 := (by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht₁)] : t^2 ≤ t).trans htr
      unfold R
      rw [min_eq_right hFar]
      calc
        _ ≤ t^2/(y^2*(r/4)) := div_le_div_of_nonneg_left (sq_nonneg t)
          (by positivity) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.le hL₁ 2) (by positivity))
        _ ≤ 8*y⁻¹ := by
          rw [← div_eq_mul_inv]
          apply (div_le_div_iff₀ (by positivity : 0 < y^2*(r/4)) hy).mpr
          have h := mul_le_mul_of_nonneg_right hFar (mul_nonneg hr.le hy.le)
          have h' := mul_le_mul_of_nonneg_right ht₂ hy.le
          nlinarith only [h,h']
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg A]) (inv_nonneg.mpr hy.le)
  have hEq : (7*t)/Real.sqrt (N*y^3) = 7*(t/Real.sqrt N)*Real.sqrt (1/y^3) := by
    rw [Real.sqrt_mul hN.le,Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  change t^2/(L^2*R)*(b₀+7*t/Real.sqrt (N*y^3)) ≤ _
  rw [hEq]
  calc
    _ ≤ (8*(A^2+1)*y⁻¹)*(b₀+7*(t/Real.sqrt N)*Real.sqrt (1/y^3)) :=
      mul_le_mul_of_nonneg_right hFactor (by positivity)
    _ = _ := by
      unfold deformedShiftT2InnerHeightEnvelope deformedShiftT1HeightEnvelope
      ring

end LevyProbe
