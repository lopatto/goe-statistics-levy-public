module

public import Gaussian.DeformedShiftT2ClippedHeightEnvelope

/-! The clipped Wick replacement is integrable on both sides of the
splitting height and at both horizontal boundary edges. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- The derivative weight below the split and the integrated-by-parts
weight above it, with both original horizontal edges. -/
def deformedShiftT2PairedHeightBudget (B ell q h : ℝ) (K : ℝ → ℝ) : ℝ :=
  (B/q)*(∫ y in ell..q, y*K y)+B*(∫ y in q..h, K y)+B*(q*K q+h*K h)

private theorem deformedShiftT2PairedHeightBudget_le_of_pointwise
    {ell q h B U V W : ℝ} (hEll : 0 < ell) (hEllQ : ell ≤ q) (hQh : q ≤ h)
    (hB : 0 ≤ B) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    {K : ℝ → ℝ} (hKC : ContinuousOn K [[ell,h]])
    (hK : ∀ y : ℝ, 0 < y → K y ≤ deformedShiftT2InnerHeightEnvelope U V W y) :
    deformedShiftT2PairedHeightBudget B ell q h K ≤
      B*((U/q*Real.log (q/ell)+V+2*W/(q*Real.sqrt ell))+
        (3*U/q+(Real.log (h/q)+2)*V+4*W/(q*Real.sqrt ell))) := by
  let H := deformedShiftT2InnerHeightEnvelope U V W
  have hq := hEll.trans_le hEllQ
  have hh := hq.trans_le hQh
  have hKC₁ : ContinuousOn K [[ell,q]] := hKC.mono (by
    rw [uIcc_of_le hEllQ,uIcc_of_le (hEllQ.trans hQh)]
    exact Icc_subset_Icc_right hQh)
  have hKC₂ : ContinuousOn K [[q,h]] := hKC.mono (by
    rw [uIcc_of_le hQh,uIcc_of_le (hEllQ.trans hQh)]
    exact Icc_subset_Icc_left hEllQ)
  have hHC₁ : ContinuousOn H [[ell,q]] :=
    continuousOn_deformedShiftT2InnerHeightEnvelope hEll hEllQ U V W
  have hHC₂ : ContinuousOn H [[q,h]] :=
    continuousOn_deformedShiftT2InnerHeightEnvelope hq hQh U V W
  have hLo : (1/q)*(∫ y in ell..q, y*K y) ≤
      U/q*Real.log (q/ell)+V+2*W/(q*Real.sqrt ell) := by
    refine le_trans ?_ (deformedShiftT2_inner_lower_height_balance hEll hEllQ hV hW)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact intervalIntegral.integral_mono_on hEllQ
      (continuousOn_id.mul hKC₁).intervalIntegrable (continuousOn_id.mul hHC₁).intervalIntegrable
      (fun y hy => mul_le_mul_of_nonneg_left (hK y (hEll.trans_le hy.1))
        (hEll.le.trans hy.1))
  have hHi : (∫ y in q..h, K y)+q*K q+h*K h ≤
      3*U/q+(Real.log (h/q)+2)*V+4*W/(q*Real.sqrt ell) := by
    refine le_trans ?_ (deformedShiftT2_inner_upper_height_balance hEll hEllQ hQh hU hW)
    exact add_le_add (add_le_add (intervalIntegral.integral_mono_on hQh hKC₂.intervalIntegrable
      hHC₂.intervalIntegrable (fun y hy => hK y (hq.trans_le hy.1)))
      (mul_le_mul_of_nonneg_left (hK q hq) hq.le)) (mul_le_mul_of_nonneg_left (hK h hh) hh.le)
  calc
    _ = B*((1/q)*(∫ y in ell..q, y*K y)+((∫ y in q..h, K y)+q*K q+h*K h)) := by
      unfold deformedShiftT2PairedHeightBudget
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hLo hHi) hB

private theorem deformedShiftT2PairedHeight_log_bounds {ell q h : ℝ}
    (hEll : 0 < ell) (hEllQ : ell ≤ q) (hQh : q ≤ h) :
    0 ≤ Real.log (h/ell) ∧ Real.log (q/ell) ≤ Real.log (h/ell) ∧
      Real.log (h/q) ≤ Real.log (h/ell) := by
  have hq := hEll.trans_le hEllQ
  have hh := hq.trans_le hQh
  refine ⟨Real.log_nonneg ((one_le_div₀ hEll).mpr (hEllQ.trans hQh)),?_⟩
  exact ⟨Real.log_le_log (div_pos hq hEll) (div_le_div_of_nonneg_right hQh hEll.le),
    Real.log_le_log (div_pos hh hq) (div_le_div_of_nonneg_left hh.le hEll hEllQ)⟩

theorem deformedShiftT2ClippedDerivative_paired_height_le
    {t A r ell q h B : ℝ} (ht : 0 < t) (hA : 0 < A) (hr : 0 < r) (htr : t ≤ r^2)
    (hEll : 0 < ell) (hEllQ : ell ≤ q) (hQh : q ≤ h) (hq₁ : q ≤ 1) (hB : 0 ≤ B) :
    deformedShiftT2PairedHeightBudget B ell q h (deformedShiftT2ClippedDerivativeEnvelope t A r) ≤
      (24*A+48)*B*(t/q)*(1+Real.log (h/ell)) := by
  have hq := hEll.trans_le hEllQ
  obtain ⟨hLog,hLo,hHi⟩ := deformedShiftT2PairedHeight_log_bounds hEll hEllQ hQh
  have hCt : t ≤ t/q := (le_div_iff₀ hq).mpr
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hq₁ ht.le)
  have hHi₀ : 0 ≤ Real.log (h/q)+3 :=
    add_nonneg (Real.log_nonneg ((one_le_div₀ hq).mpr hQh)) (by norm_num)
  have hScale : Real.log (h/ell)+3 ≤ 3*(1+Real.log (h/ell)) := by linarith only [hLog]
  have hBudget := deformedShiftT2PairedHeightBudget_le_of_pointwise
    (U:=8*A*t) (V:=16*t) (W:=0) hEll hEllQ hQh hB (by positivity) (by positivity) le_rfl
    (continuousOn_deformedShiftT2ClippedDerivativeEnvelope ht hA hr hEll (hEllQ.trans hQh))
    (fun y hy => deformedShiftT2ClippedDerivativeEnvelope_le ht hA hr hy htr)
  refine hBudget.trans ?_
  calc
    _ = B*((8*A*(t/q))*(Real.log (q/ell)+3)+(16*t)*(Real.log (h/q)+3)) := by
      simp only [mul_zero,zero_div,add_zero]
      ring
    _ ≤ B*((8*A*(t/q))*(Real.log (h/ell)+3)+(16*(t/q))*(Real.log (h/ell)+3)) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hB
      · exact mul_le_mul_of_nonneg_left (add_le_add hLo (le_refl 3)) (by positivity)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hCt (by norm_num)) (add_le_add hHi (le_refl 3))
          hHi₀ (by positivity)
    _ ≤ B*((8*A*(t/q))*(3*(1+Real.log (h/ell)))+(16*(t/q))*(3*(1+Real.log (h/ell)))) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hScale (by positivity))
        (mul_le_mul_of_nonneg_left hScale (by positivity))) hB
    _ = _ := by ring

theorem deformedShiftT2ClippedValue_paired_height_le
    {N t A r b₀ ell q h B : ℝ} (hN : 0 < N) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hA : 0 < A) (hr : 0 < r) (htr : t ≤ r^2) (hb₀ : 0 ≤ b₀)
    (hEll : 0 < ell) (hEllQ : ell ≤ q) (hQh : q ≤ h) (hB : 0 ≤ B) :
    deformedShiftT2PairedHeightBudget B ell q h (deformedShiftT2ClippedValueEnvelope N t A r b₀) ≤
      (336*(A^2+1))*B*((b₀+1)*(1+Real.log (h/ell))+t/(q*Real.sqrt (N*ell))) := by
  obtain ⟨hLog,_,hHi⟩ := deformedShiftT2PairedHeight_log_bounds hEll hEllQ hQh
  have hScale : Real.log (h/q)+3 ≤ 3*(1+Real.log (h/ell)) := by linarith only [hLog,hHi]
  let C := 8*(A^2+1)
  let V := C*b₀
  let W := (7*C)*(t/Real.sqrt N)
  have hC : 0 ≤ C := by unfold C; positivity
  have hV : 0 ≤ V := mul_nonneg hC hb₀
  have hW : 0 ≤ W := by unfold W; positivity
  have hBudget := deformedShiftT2PairedHeightBudget_le_of_pointwise
    (U:=0) (V:=V) (W:=W) hEll hEllQ hQh hB le_rfl hV hW
    (continuousOn_deformedShiftT2ClippedValueEnvelope hN ht hA hr hEll (hEllQ.trans hQh) b₀)
    (fun y hy => (deformedShiftT2ClippedValueEnvelope_le hN ht ht₁ hA hr hb₀ hy htr).trans_eq
      (by congr 1; unfold W C; ring))
  refine hBudget.trans ?_
  have hAlgebra : 6*W/(q*Real.sqrt ell)=(42*C)*(t/(q*Real.sqrt (N*ell))) := by
    unfold W
    rw [Real.sqrt_mul hN.le]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  have hLead : V*(Real.log (h/q)+3) ≤ (42*C)*((b₀+1)*(1+Real.log (h/ell))) := by
    calc
      _ ≤ V*(3*(1+Real.log (h/ell))) := mul_le_mul_of_nonneg_left hScale hV
      _ = C*((3*b₀)*(1+Real.log (h/ell))) := by unfold V; ring
      _ ≤ C*((42*(b₀+1))*(1+Real.log (h/ell))) := by
        have hB' : 3*b₀ ≤ 42*(b₀+1) := by linarith only [hb₀]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hB' (by linarith only [hLog])) hC
      _ = _ := by ring
  calc
    _ = B*(V*(Real.log (h/q)+3)+6*W/(q*Real.sqrt ell)) := by simp only [zero_div,zero_mul,zero_add]; ring
    _ ≤ B*((42*C)*((b₀+1)*(1+Real.log (h/ell)))+(42*C)*(t/(q*Real.sqrt (N*ell)))) := by
      rw [hAlgebra]
      exact mul_le_mul_of_nonneg_left (add_le_add hLead le_rfl) hB
    _ = _ := by unfold C; ring

end LevyProbe
