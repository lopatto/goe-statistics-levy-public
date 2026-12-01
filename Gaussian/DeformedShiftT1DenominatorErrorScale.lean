module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! The full height-plus-time Ward denominator leaves a common inverse
square height bound for the signed T1 errors. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- The four scalar contributions that remain after summing inverse
reciprocal powers have one common `1/(N*a²)` scale. -/
theorem deformedShift_T1_denominator_error_budget
    {N a t L c F J p C₂ C₃ C₄ C₈ : ℝ}
    (hN : 0 < N) (ha : 0 < a) (ht : 0 ≤ t) (hL : 0 < L)
    (haL : a ≤ L) (hc : 0 ≤ c) (htL : t ≤ c*L)
    (hF : 0 ≤ F) (hJ : 0 ≤ J) (hFL : F ≤ J*L/Real.sqrt (N*a))
    (hp : 0 ≤ p) (hpL : L*p ≤ a)
    (h₂ : 0 ≤ C₂) (h₃ : 0 ≤ C₃) (h₄ : 0 ≤ C₄) (h₈ : 0 ≤ C₈) :
    N*(C₂*(t^2/(N^2*a^2*L^2))+
      C₃*((t^3/(N^2*a^2)+t^2/(N^2*a))/L^3)+
      C₄*(F^4/L^4)+C₈*(F^4*p/(a*L^3))) ≤
      (C₂*c^2+C₃*(c^3+c^2)+(C₄+C₈)*J^4)/(N*a^2) := by
  let w := Real.sqrt (N*a)
  have hw : 0 < w := Real.sqrt_pos.2 (mul_pos hN ha)
  have ht' : t/L ≤ c := (div_le_iff₀ hL).2 htL
  have ha' : a/L ≤ 1 := (div_le_one hL).2 haL
  have hF' : F/L ≤ J/w := by
    refine (div_le_div_of_nonneg_right hFL hL.le).trans_eq ?_
    change J*L/w/L = J/w
    field_simp [hL.ne',hw.ne']
  have hw₄ : w^4 = N^2*a^2 := by
    have hw₂ : w^2 = N*a := Real.sq_sqrt (mul_nonneg hN.le ha.le)
    rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,hw₂,mul_pow]
  have hB₂ : N*(t^2/(N^2*a^2*L^2)) ≤ c^2/(N*a^2) := by
    calc
      _ = (t/L)^2/(N*a^2) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht' _) (by positivity)
  have hB₃ : N*((t^3/(N^2*a^2)+t^2/(N^2*a))/L^3) ≤ (c^3+c^2)/(N*a^2) := by
    calc
      _ = ((t/L)^3+(t/L)^2*(a/L))/(N*a^2) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (add_le_add
        (pow_le_pow_left₀ (by positivity) ht' _)
        ((mul_le_mul (pow_le_pow_left₀ (by positivity) ht' _) ha'
          (by positivity) (by positivity)).trans_eq (mul_one _))) (by positivity)
  have hB₄ : N*(F^4/L^4) ≤ J^4/(N*a^2) := by
    calc
      _ = N*(F/L)^4 := by rw [div_pow]
      _ ≤ N*(J/w)^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hF' _) hN.le
      _ = _ := by rw [div_pow,hw₄]; field_simp
  have hB₈ : N*(F^4*p/(a*L^3)) ≤ J^4/(N*a^2) := by
    calc
      _ = (N*(F^4/L^4))*(L*p/a) := by field_simp
      _ ≤ N*(F^4/L^4) := mul_le_of_le_one_right (by positivity) ((div_le_one ha).2 hpL)
      _ ≤ _ := hB₄
  calc
    _ = C₂*(N*(t^2/(N^2*a^2*L^2)))+
        C₃*(N*((t^3/(N^2*a^2)+t^2/(N^2*a))/L^3))+
        C₄*(N*(F^4/L^4))+C₈*(N*(F^4*p/(a*L^3))) := by ring
    _ ≤ C₂*(c^2/(N*a^2))+C₃*((c^3+c^2)/(N*a^2))+
        C₄*(J^4/(N*a^2))+C₈*(J^4/(N*a^2)) :=
      add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hB₂ h₂) (mul_le_mul_of_nonneg_left hB₃ h₃))
        (mul_le_mul_of_nonneg_left hB₄ h₄)) (mul_le_mul_of_nonneg_left hB₈ h₈)
    _ = _ := by ring

end LevyProbe
