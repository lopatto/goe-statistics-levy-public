module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Scalar compression of the two measured Wick errors in LSY v4 §6.7. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- The radius-dependent two-height errors have respectively one and
two inverse powers of the clipped second-height radius. -/
theorem deformedShift_T2_wickRates_le
    {N a b R t K p : ℝ} (hN : 0 < N) (ha : 0 < a) (hb : 0 < b)
    (hR : 0 < R) (hRb : R ≤ b) (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hp' : p ≤ 1/N) :
    (2*t^2*(5*K/(N*a*R)+11/(a*b)*p)+t^2*(K+2)^2/(N*a*b) ≤
      200*(K+3)^2*t^2/(N*a*R)) ∧
    (2*t^2*(32*K/(N*a*R^2)+81/(a*b^2)*p)+
      t^2*(K+2)/a*(2*K/(N*b*R)+5/(N*b^2)) ≤
      200*(K+3)^2*t^2/(N*a*R^2)) := by
  have hR' : 0 ≤ R/b := by positivity
  have hRb' : R/b ≤ 1 := (div_le_one hb).2 hRb
  have hRb₂ : (R/b)^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hR' hRb' 2
  have hP : N*p ≤ 1 := by
    calc
      _ ≤ N*(1/N) := mul_le_mul_of_nonneg_left hp' hN.le
      _ = _ := by field_simp
  have hpr : N*p*(R/b) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hP hRb' hR' zero_le_one
  have hpr₂ : N*p*(R/b)^2 ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hP hRb₂ (sq_nonneg _) zero_le_one
  constructor
  · have hC : 10*K+22*(N*p*(R/b))+(K+2)^2*(R/b) ≤ 200*(K+3)^2 := by
      have h₁ := mul_le_mul_of_nonneg_left hpr (by norm_num : (0:ℝ) ≤ 22)
      have h₂ := mul_le_mul_of_nonneg_left hRb' (sq_nonneg (K+2))
      nlinarith only [h₁,h₂,hK,sq_nonneg K]
    calc
      _ = t^2/(N*a*R)*(10*K+22*(N*p*(R/b))+(K+2)^2*(R/b)) := by
        field_simp [hN.ne',ha.ne',hb.ne',hR.ne'] <;> ring
      _ ≤ t^2/(N*a*R)*(200*(K+3)^2) :=
        mul_le_mul_of_nonneg_left hC (by positivity)
      _ = _ := by ring
  · have hC : 64*K+162*(N*p*(R/b)^2)+(K+2)*(2*K*(R/b)+5*(R/b)^2) ≤
        200*(K+3)^2 := by
      have h₁ := mul_le_mul_of_nonneg_left hpr₂ (by norm_num : (0:ℝ) ≤ 162)
      have h₂ := mul_le_mul_of_nonneg_left hRb' (by positivity : 0 ≤ 2*K)
      have h₃ := mul_le_mul_of_nonneg_left hRb₂ (by norm_num : (0:ℝ) ≤ 5)
      have h₄ := mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (by positivity : 0 ≤ K+2)
      nlinarith only [h₁,h₄,hK,sq_nonneg K]
    calc
      _ = t^2/(N*a*R^2)*(64*K+162*(N*p*(R/b)^2)+(K+2)*(2*K*(R/b)+5*(R/b)^2)) := by
        field_simp [hN.ne',ha.ne',hb.ne',hR.ne'] <;> ring
      _ ≤ t^2/(N*a*R^2)*(200*(K+3)^2) :=
        mul_le_mul_of_nonneg_left hC (by positivity)
      _ = _ := by ring

end LevyProbe
