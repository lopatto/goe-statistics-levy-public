module

public import Gaussian.DeformedShiftT2ClippedOuterHeight

/-! The inner Cauchy loss and the outer Ward gain combine at the
physical heat-profile clock, with both logarithmic factors explicit. -/

@[expose] public section
noncomputable section

namespace LevyProbe

/-- Constants from the differentiated and undifferentiated inner Wick profiles. -/
def deformedShiftT2ClippedInnerConstant (A b₀ : ℝ) : ℝ :=
  (24*A+48)+336*(A^2+1)*(b₀+2)

theorem deformedShiftT2ClippedInner_absorb
    {N t A b₀ ell q h B : ℝ} (hEll : 0 < ell) (hEllQ : ell ≤ q)
    (hQt : q ≤ t) (hth : t ≤ h) (hNEll : 1 ≤ N*ell) (hB : 0 ≤ B) (hb₀ : 0 ≤ b₀) :
    (24*A+48)*B*(t/q)*(1+Real.log (h/ell))+
      (336*(A^2+1))*B*((b₀+1)*(1+Real.log (h/ell))+t/(q*Real.sqrt (N*ell))) ≤
        deformedShiftT2ClippedInnerConstant A b₀*B*(t/q)*(1+Real.log (h/ell)) := by
  have hq := hEll.trans_le hEllQ
  have hT : 1 ≤ t/q := (one_le_div₀ hq).mpr hQt
  have hLog : 0 ≤ Real.log (h/ell) :=
    Real.log_nonneg ((one_le_div₀ hEll).mpr (hEllQ.trans (hQt.trans hth)))
  have hRoot : 1 ≤ Real.sqrt (N*ell) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hNEll
  have hExtra : t/(q*Real.sqrt (N*ell)) ≤ (t/q)*(1+Real.log (h/ell)) := by
    calc
      _ ≤ t/q := div_le_div_of_nonneg_left (le_trans hq.le hQt) hq
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hRoot hq.le)
      _ ≤ _ := by simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (show 1 ≤ 1+Real.log (h/ell) by linarith only [hLog])
          (show 0 ≤ t/q by positivity))
  have hBase : (b₀+1)*(1+Real.log (h/ell)) ≤ (b₀+1)*(t/q)*(1+Real.log (h/ell)) := by
    have h := mul_le_mul_of_nonneg_left hT (show 0 ≤ b₀+1 by positivity)
    rw [mul_one] at h
    exact mul_le_mul_of_nonneg_right h (by positivity)
  calc
    _ ≤ (24*A+48)*B*(t/q)*(1+Real.log (h/ell))+
      (336*(A^2+1))*B*((b₀+1)*(t/q)*(1+Real.log (h/ell))+(t/q)*(1+Real.log (h/ell))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hBase hExtra) (by positivity))
    _ = _ := by unfold deformedShiftT2ClippedInnerConstant; ring

theorem deformedShiftT2ClippedWick_product_height_le
    {N t A b₀ ell q h B K s O J : ℝ} (hN : 0 < N) (hA : 0 < A) (hb₀ : 0 ≤ b₀)
    (hEll : 0 < ell) (hEllQ : ell ≤ q) (hQt : q ≤ t) (hth : t ≤ h) (hNEll : 1 ≤ N*ell)
    (hB : 0 ≤ B) (hJ₀ : 0 ≤ J)
    (hO : O ≤ (4*A+2)*B/t*(1+Real.log (t/q)))
    (hJ : J ≤ (24*A+48)*B*(t/q)*(1+Real.log (h/ell))+
      (336*(A^2+1))*B*((b₀+1)*(1+Real.log (h/ell))+t/(q*Real.sqrt (N*ell)))) :
    (200*(K+3)^2*|s| /N)*(O*J) ≤
      (200*(4*A+2)*deformedShiftT2ClippedInnerConstant A b₀*B^2)*
        ((K+3)^2*|s| /(N*q)*(1+Real.log (t/q))*(1+Real.log (h/ell))) := by
  have hq := hEll.trans_le hEllQ
  have ht := hq.trans_le hQt
  have hLog : 0 ≤ Real.log (t/q) := Real.log_nonneg ((one_le_div₀ hq).mpr hQt)
  have hOuter : 0 ≤ (4*A+2)*B/t*(1+Real.log (t/q)) := by positivity
  have hInner := deformedShiftT2ClippedInner_absorb (A:=A) hEll hEllQ hQt hth hNEll hB hb₀
  calc
    _ ≤ (200*(K+3)^2*|s| /N)*(((4*A+2)*B/t*(1+Real.log (t/q)))*
        (deformedShiftT2ClippedInnerConstant A b₀*B*(t/q)*(1+Real.log (h/ell)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hO (hJ.trans hInner) hJ₀ hOuter) (by positivity)
    _ = _ := by field_simp [hN.ne',hq.ne',ht.ne']

end LevyProbe
