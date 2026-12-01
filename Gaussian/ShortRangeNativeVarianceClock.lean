module

public import Gaussian.ShortRangeDuhamelPowerScales
import Mathlib.Tactic.FieldSimp

/-! Use the actual variance time while keeping the source power estimates. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter

namespace LevyProbe

/-- The actual original variance time has an exact exponent at each size.
The quantitative estimates may use any deterministic lower power bound. -/
theorem exists_shortRange_native_variance_exponent {N t₀ : ℝ}
    (hN : 1 < N) (ht₀ : 0 < t₀) (hBase : 1 ≤ N*t₀) :
    ∃ ω : ℝ, 0 ≤ ω ∧ N^ω/N = t₀ ∧
      ∀ ζ : ℝ, N^ζ ≤ N*t₀ → ζ ≤ ω := by
  let ω := Real.log (N*t₀)/Real.log N
  have hN₀ : 0 < N := zero_lt_one.trans hN
  have hNt : 0 < N*t₀ := mul_pos hN₀ ht₀
  have hLog : 0 < Real.log N := Real.log_pos hN
  have hω : 0 ≤ ω := div_nonneg (Real.log_nonneg hBase) hLog.le
  have hClock : N^ω = N*t₀ := by
    rw [Real.rpow_def_of_pos hN₀]
    have hScale : Real.log N*ω = Real.log (N*t₀) := by
      dsimp only [ω]
      field_simp
    rw [hScale,Real.exp_log hNt]
  refine ⟨ω,hω,by rw [hClock]; field_simp,?_⟩
  intro ζ hζ
  by_contra! hGt
  have hLess := Real.rpow_lt_rpow_of_exponent_lt hN hGt
  rw [hClock] at hLess
  exact hLess.not_ge hζ

/-- A fixed variance prefactor is absorbed by any strict reserve in the
lower time exponent. This keeps the original variable variance clock. -/
theorem eventually_shortRange_native_variance_lower {τ ωref ω₀ : ℝ}
    (hτ : 0 < τ) (hLess : ωref < ω₀) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^ωref/(n:ℝ) ≤ τ*(n:ℝ)^(ω₀-1) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_shortRangeConstant_le_nat_rpow τ⁻¹ (sub_pos.mpr hLess)] with n hn hSize
  have hN : (0:ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hScale := mul_le_mul_of_nonneg_right hSize (Real.rpow_nonneg hN.le ωref)
  rw [← Real.rpow_add hN,sub_add_cancel,← one_div,one_div_mul_eq_div] at hScale
  have hTop : (n:ℝ)^ωref ≤ τ*(n:ℝ)^ω₀ := by
    simpa only [mul_comm _ τ] using (div_le_iff₀ hτ).mp hScale
  rw [Real.rpow_sub hN,Real.rpow_one,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hTop hN.le

end LevyProbe
