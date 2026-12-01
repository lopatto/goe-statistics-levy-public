module

public import Gaussian.ShortRangeFiniteSpeedTail
import Mathlib.Tactic.FieldSimp

/-! The microscopic time window keeps the finite-speed Grönwall factor bounded. -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace LevyProbe

/-- At `ν = N/(R W)`, the full weighted drift exponent is bounded uniformly whenever
the active far drift is at most a constant times `W`. -/
theorem shortRange_finiteSpeed_drift_mul_time_le {N R r W K H C S T : ℝ}
    (hN : 0 < N) (hR : 1 ≤ R) (hr : 0 ≤ r) (hrR : r ≤ R) (hW : 1 ≤ W)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hKC : K*R/N ≤ C) (hH : 0 ≤ H) (hHS : H/W ≤ S)
    (hT : T ≤ 2*R/N) :
    let ν := N/(R*W)
    let Λ := 2*R*(Real.exp 1*ν^2/N)+(ν^2/2+ν*K/2)*(2*r/N)+ν*H+(ν^2+ν*K)/N
    Λ*T ≤ 4*Real.exp 1+4+4*C+2*S := by
  intro ν Λ
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  have hν : 0 ≤ ν := by unfold ν; positivity
  have hΛ : 0 ≤ Λ := by unfold Λ; positivity
  have hR_inv : R⁻¹ ≤ 1 := (inv_le_one₀ hR₀).2 hR
  have hWR : 1 ≤ W^2 := by nlinarith only [hW, sq_nonneg (W-1)]
  have hrr : r/R ≤ 1 := (div_le_one₀ hR₀).2 hrR
  have hrr₀ : 0 ≤ r/R := div_nonneg hr hR₀.le
  have hφ : Λ*(2*R/N) = 4*Real.exp 1/W^2+2*(r/R)/W^2+2*(K*R/N)*(r/R)/W+2*(H/W)+
      2*R⁻¹/W^2+2*(K*R/N)*R⁻¹/W := by
    unfold Λ ν
    field_simp [hN.ne',hR₀.ne',hW₀.ne']
    ring
  have hFirst : 4*Real.exp 1/W^2 ≤ 4*Real.exp 1 := div_le_self (by positivity) hWR
  have hSecond : 2*(r/R)/W^2 ≤ 2 := (div_le_self (by positivity) hWR).trans (by linarith only [hrr])
  have hThird : 2*(K*R/N)*(r/R)/W ≤ 2*C := by
    apply (div_le_self (by positivity) hW).trans
    calc
      _ ≤ 2*C*(r/R) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKC (by norm_num)) hrr₀
      _ ≤ 2*C*1 := mul_le_mul_of_nonneg_left hrr (by positivity)
      _ = _ := mul_one _
  have hFourth : 2*(H/W) ≤ 2*S := mul_le_mul_of_nonneg_left hHS (by norm_num)
  have hFifth : 2*R⁻¹/W^2 ≤ 2 := (div_le_self (by positivity) hWR).trans (by linarith only [hR_inv])
  have hLast : 2*(K*R/N)*R⁻¹/W ≤ 2*C := by
    apply (div_le_self (by positivity) hW).trans
    calc
      _ ≤ 2*C*R⁻¹ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKC (by norm_num))
        (inv_nonneg.mpr hR₀.le)
      _ ≤ 2*C*1 := mul_le_mul_of_nonneg_left hR_inv (by positivity)
      _ = _ := mul_one _
  refine (mul_le_mul_of_nonneg_left hT hΛ).trans ?_
  rw [hφ]
  linarith only [hFirst,hSecond,hThird,hFourth,hFifth,hLast]

/-- At the native large-size scale, any logarithmic loss is dominated by a positive power. -/
theorem eventually_shortRange_log_budget_le {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, C*(1+Real.log (n:ℝ))/((n:ℝ)^ε) ≤ 2*C := by
  have hCast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₀ := (isLittleO_log_rpow_atTop hε).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [hCast.eventually h₀,eventually_ge_atTop (1:ℕ)] with n hn hN
  have hN₁ : (1:ℝ) ≤ n := by exact_mod_cast hN
  have hPow : 1 ≤ (n:ℝ)^ε := Real.one_le_rpow hN₁ hε.le
  have hLog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hN₁
  simp only [Real.norm_eq_abs,abs_of_nonneg hLog,abs_of_nonneg (zero_le_one.trans hPow),one_mul] at hn
  apply (div_le_iff₀ (zero_lt_one.trans_le hPow)).mpr
  calc
    _ ≤ C*((n:ℝ)^ε+(n:ℝ)^ε) := mul_le_mul_of_nonneg_left (add_le_add hPow hn) hC
    _ = _ := by ring

end LevyProbe
