module

public import Gaussian.DeformedShiftT1QuadraticError
public import Gaussian.DeformedShiftCavityRadiusMean

/-! A clipped disk has its own Cauchy cost, which is compensated by the
quadratic time restriction before the native Ward sum. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- The normalized T1 quadratic budget stays at the same local-law rate
when the disk is clipped, since then t/R is bounded. -/
theorem deformedShift_T1_quadraticClipped_budget_le
    {N a t R L c K C p : ℝ} (hN : 1 ≤ N) (ha : 0 < a) (ht : 0 ≤ t)
    (hR : 0 < R) (haL : a ≤ L) (hc : 0 ≤ c) (htL : t ≤ c*L)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hp : p ≤ 1/N^2) (hClip : a ≤ 2*R ∨ t ≤ 4*R) :
    (C*t^2*((K/(N*a))^2+(2/a)^2*p)+
      C*(2*t^2/N)*(2*K/(N*a*R)+(5/a^2)*p))/L^2 ≤
      64*C*(K+1)^2*(c+1)^2/(N^2*a^2) := by
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hL : 0 < L := ha.trans_le haL
  have hP₁ : (2/a)^2*p ≤ 4/(N^2*a^2) := by
    refine (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans_eq ?_
    field_simp
    norm_num
  have hP₂ : (5/a^2)*p ≤ 5/(N*a^2) := by
    calc
      _ ≤ (5/a^2)*(1/N^2) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 5/(N^2*a^2) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hN₀.le (sub_nonneg.2 hN)]) (sq_nonneg _))
  have hT := (div_le_iff₀ hL).2 htL
  have hU : (t/L)^2 ≤ c^2 := pow_le_pow_left₀ (by positivity) hT 2
  have hV : (t/L)^2*(a/R) ≤ 2*c^2+4*c := by
    rcases hClip with haR | htR
    · have ha₂ : a/R ≤ 2 := (div_le_iff₀ hR).2 haR
      refine (mul_le_mul hU ha₂ (by positivity) (sq_nonneg _)).trans ?_
      linarith only [hc]
    · have ht₄ : t/R ≤ 4 := (div_le_iff₀ hR).2 htR
      have ha₁ : a/L ≤ 1 := (div_le_one hL).2 haL
      calc
        _ = (t/L)*(t/R)*(a/L) := by ring
        _ ≤ c*4*1 := mul_le_mul (mul_le_mul hT ht₄ (by positivity) hc) ha₁ (by positivity) (by positivity)
        _ ≤ _ := by nlinarith only [sq_nonneg c]
  have hK₁ : K^2+14 ≤ 14*(K+1)^2 := by nlinarith only [hK,sq_nonneg K]
  have hK₂ : K ≤ (K+1)^2 := by nlinarith only [hK,sq_nonneg K]
  calc
    _ ≤ (C*t^2*((K/(N*a))^2+4/(N^2*a^2))+
        C*(2*t^2/N)*(2*K/(N*a*R)+5/(N*a^2)))/L^2 :=
      div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hP₁) (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hP₂) (by positivity))) (sq_nonneg _)
    _ = (C/(N^2*a^2))*((t/L)^2*(K^2+14)+4*K*((t/L)^2*(a/R))) := by
      field_simp [hN₀.ne',ha.ne',hR.ne',hL.ne']
      ring
    _ ≤ (C/(N^2*a^2))*(c^2*(K^2+14)+4*K*(2*c^2+4*c)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hU (by positivity))
        (mul_le_mul_of_nonneg_left hV (by positivity))) (by positivity)
    _ ≤ (C/(N^2*a^2))*(c^2*(14*(K+1)^2)+4*(K+1)^2*(2*c^2+4*c)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hK₁ (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK₂ (by norm_num)) (by positivity))) (by positivity)
    _ = (C/(N^2*a^2))*((K+1)^2*(22*c^2+16*c)) := by ring
    _ ≤ (C/(N^2*a^2))*((K+1)^2*(64*(c+1)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by nlinarith only [hc,sq_nonneg c]) (sq_nonneg _)) (by positivity)
    _ = _ := by ring

end LevyProbe
