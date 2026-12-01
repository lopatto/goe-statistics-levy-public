module

public import Gaussian.DeformedShiftT2ClippedHeightBalance

/-! The outer Ward factor uses the time floor below the independent
increment and the height floor above it. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- The height-dependent part of the outer Wick Ward factor. -/
def deformedShiftT2ClippedOuterEnvelope (t A y : ℝ) : ℝ :=
  1/(y*(y+t/(2*A)))

theorem continuousOn_deformedShiftT2ClippedOuterEnvelope
    {t A a b : ℝ} (ht : 0 < t) (hA : 0 < A) (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (deformedShiftT2ClippedOuterEnvelope t A) [[a,b]] := by
  apply continuousOn_const.div (continuousOn_id.mul (continuousOn_id.add continuousOn_const))
  intro y hy
  rw [uIcc_of_le hab] at hy
  have hY := ha.trans_le hy.1
  exact (show 0 < y*(y+t/(2*A)) by positivity).ne'

theorem deformedShiftT2ClippedOuter_paired_height_le
    {t A ell q h B : ℝ} (hA : 0 < A) (hEll : 0 < ell)
    (hEllQ : ell ≤ q) (hQt : q ≤ t) (hth : t ≤ h) (hB : 0 ≤ B) :
    deformedShiftT2PairedHeightBudget B ell q h (deformedShiftT2ClippedOuterEnvelope t A) ≤
      (4*A+2)*B/t*(1+Real.log (t/q)) := by
  let L (y : ℝ) := y+t/(2*A)
  let K := deformedShiftT2ClippedOuterEnvelope t A
  have hq := hEll.trans_le hEllQ
  have ht := hq.trans_le hQt
  have hh := ht.trans_le hth
  have hL₀ (y : ℝ) (hy : 0 < y) : 0 < L y := by unfold L; positivity
  have hLy (y : ℝ) : y ≤ L y := le_add_of_nonneg_right (by positivity)
  have hLt (y : ℝ) (hy : 0 < y) : t/(2*A) ≤ L y := le_add_of_nonneg_left hy.le
  have hKC {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : ContinuousOn K [[a,b]] :=
    continuousOn_deformedShiftT2ClippedOuterEnvelope ht hA ha hab
  have hPoint (y : ℝ) (hy : 0 < y) : y*K y = 1/L y := by
    change y*(1/(y*L y))=1/L y
    field_simp [hy.ne',(hL₀ y hy).ne']
  have hInv (y : ℝ) (hy : 0 < y) : 1/L y ≤ 2*A/t := by
    calc
      _ ≤ 1/(t/(2*A)) := div_le_div_of_nonneg_left zero_le_one (by positivity) (hLt y hy)
      _ = _ := by rw [one_div,inv_div]
  have hKTime (y : ℝ) (hy : 0 < y) : K y ≤ (2*A/t)*y⁻¹ := by
    change 1/(y*L y) ≤ _
    calc
      _ ≤ 1/(y*(t/(2*A))) := div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left (hLt y hy) hy.le)
      _ = _ := by rw [one_div,mul_inv,inv_div,mul_comm]
  have hKHeight (y : ℝ) (hy : 0 < y) : K y ≤ (y⁻¹)^2 := by
    change 1/(y*L y) ≤ _
    calc
      _ ≤ 1/(y*y) := div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left (hLy y) hy.le)
      _ = _ := by rw [one_div,mul_inv,pow_two]
  have hLow : (∫ y in ell..q, y*K y) ≤ (2*A/t)*q := by
    calc
      _ ≤ ∫ _y : ℝ in ell..q, 2*A/t :=
        intervalIntegral.integral_mono_on hEllQ
          (continuousOn_id.mul (hKC hEll hEllQ)).intervalIntegrable intervalIntegrable_const
          (fun y hy => (hPoint y (hEll.trans_le hy.1)).trans_le (hInv y (hEll.trans_le hy.1)))
      _ = (q-ell)*(2*A/t) := by rw [intervalIntegral.integral_const,smul_eq_mul]
      _ ≤ _ := by
        rw [mul_comm (2*A/t) q]
        exact mul_le_mul_of_nonneg_right (sub_le_self _ hEll.le) (by positivity)
  have hCoreC : ContinuousOn (fun y : ℝ => y⁻¹) [[q,t]] := continuousOn_id.inv₀ (fun y hy => by
    rw [uIcc_of_le hQt] at hy
    exact (hq.trans_le hy.1).ne')
  have hCore : (∫ y in q..t, K y) ≤ (2*A/t)*Real.log (t/q) := by
    calc
      _ ≤ ∫ y in q..t, (2*A/t)*y⁻¹ :=
        intervalIntegral.integral_mono_on hQt (hKC hq hQt).intervalIntegrable
          (hCoreC.intervalIntegrable.const_mul _) (fun y hy => hKTime y (hq.trans_le hy.1))
      _ = _ := by rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hq ht]
  have hTailC : ContinuousOn (fun y : ℝ => y⁻¹) [[t,h]] := continuousOn_id.inv₀ (fun y hy => by
    rw [uIcc_of_le hth] at hy
    exact (ht.trans_le hy.1).ne')
  have hTail : (∫ y in t..h, K y) ≤ 1/t := by
    calc
      _ ≤ ∫ y in t..h, (y⁻¹)^2 :=
        intervalIntegral.integral_mono_on hth (hKC ht hth).intervalIntegrable
          (hTailC.pow 2).intervalIntegrable (fun y hy => hKHeight y (ht.trans_le hy.1))
      _ = t⁻¹-h⁻¹ := integral_inv_height_sq_of_pos ht hh
      _ ≤ _ := by rw [one_div]; exact sub_le_self _ (inv_nonneg.mpr hh.le)
  have hUpper : (∫ y in q..h, K y) ≤ (2*A/t)*Real.log (t/q)+1/t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hKC hq hQt).intervalIntegrable
      (hKC ht hth).intervalIntegrable]
    exact add_le_add hCore hTail
  have hEdgeQ : q*K q ≤ 2*A/t := (hPoint q hq).trans_le (hInv q hq)
  have hEdgeH : h*K h ≤ 1/t := (hPoint h hh).trans_le
    (div_le_div_of_nonneg_left zero_le_one ht (hth.trans (hLy h)))
  have hLog : 0 ≤ Real.log (t/q) := Real.log_nonneg ((one_le_div₀ hq).mpr hQt)
  change deformedShiftT2PairedHeightBudget B ell q h K ≤ _
  unfold deformedShiftT2PairedHeightBudget
  calc
    _ ≤ (B/q)*((2*A/t)*q)+ B*((2*A/t)*Real.log (t/q)+1/t)+B*(2*A/t+1/t) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hLow (by positivity))
        (mul_le_mul_of_nonneg_left hUpper hB)) (mul_le_mul_of_nonneg_left (add_le_add hEdgeQ hEdgeH) hB)
    _ = (4*A+2)*B/t+(2*A)*B/t*Real.log (t/q) := by field_simp [hq.ne',ht.ne']; ring
    _ ≤ (4*A+2)*B/t+((4*A+2)*B/t)*Real.log (t/q) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hA]) hB) ht.le) hLog)
    _ = _ := by ring

end LevyProbe
