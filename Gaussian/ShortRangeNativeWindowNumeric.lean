module

public import Gaussian.ShortRangeFiniteSpeedOriginalBudgets

/-! The original time and inverse-gap drift budgets fit the native parabolic inputs. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter

namespace LevyProbe

/-- The logarithmic correction to the global exterior-force bound is
absorbed by the original polynomial drift envelope. -/
theorem eventually_shortRange_native_forcePolynomial {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)+B*Real.log (n:ℝ) ≤ (n:ℝ)^(4:ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_shortRangeConstant_le_nat_rpow (1+B) (by norm_num : (0:ℝ) < 3)] with n hn h
  let N := (n:ℝ)
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN := zero_lt_one.trans_le hN₁
  have hLog : Real.log N ≤ N := (Real.log_le_sub_one_of_pos hN).trans (sub_le_self _ zero_le_one)
  calc
    _ ≤ N+B*N := add_le_add le_rfl (mul_le_mul_of_nonneg_left hLog hB)
    _ = N*(1+B) := by ring
    _ ≤ N*N^(3:ℝ) := mul_le_mul_of_nonneg_left h hN.le
    _ = N^(1:ℝ)*N^(3:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hN]; norm_num <;> rfl

/-- A positive power gap between the physical time exponent and one
places the whole physical window inside every positive integer mesh range. -/
theorem eventually_shortRange_native_timeGuard {ω₁ : ℝ} (hω₁ : ω₁ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, T ≤ 10*(n:ℝ)^ω₁/(n:ℝ) → T ≤ 1 := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_shortRangeConstant_le_nat_rpow 10 (sub_pos.mpr hω₁)] with n hn h T ht
  have hN : (0:ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  refine ht.trans ((div_le_one₀ hN).mpr ?_)
  have hg := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hN.le ω₁)
  rwa [← Real.rpow_add hN,sub_add_cancel,Real.rpow_one] at hg

end LevyProbe
