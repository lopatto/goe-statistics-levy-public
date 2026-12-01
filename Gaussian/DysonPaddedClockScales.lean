module

public import Gaussian.DysonPaddedDilation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The padded time scales preserve the original short-time powers. -/

@[expose] public section

namespace LevyProbe

/-- Passing from (N) to (2N-1) and compressing variance time preserves
the exact time exponents in the native upper and smoothing lower bounds. -/
theorem dysonPadded_clock_power_bounds (n : ℕ) {T t₀ K τ ω₀ ω₁ : ℝ}
    (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hω₀ : ω₀ ≤ 1) (hω₁ : 0 ≤ ω₁)
    (hLower : τ*((n+1:ℕ):ℝ)^(ω₀-1) ≤ t₀)
    (hUpper : T ≤ K*((n+1:ℕ):ℝ)^(ω₁-1)) :
    let a := dysonPaddedEnergyScale n
    let M := ((2*n+1:ℕ):ℝ)
    (τ/2)*M^(ω₀-1) ≤ a*t₀ ∧ a*T ≤ K*M^(ω₁-1) := by
  intro a M
  let N := ((n+1:ℕ):ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hM : 0 < M := by unfold M; positivity
  have hNM : N ≤ M := by unfold N M; push_cast; linarith
  have ha := dysonPaddedEnergyScale_pos n
  have hab := dysonPaddedEnergyScale_bounds n
  have hMul : a*M = N := by
    rw [mul_comm]
    exact mul_dysonPaddedEnergyScale n
  have hPow₀ : M^(ω₀-1) ≤ N^(ω₀-1) :=
    Real.rpow_le_rpow_of_nonpos hN hNM (sub_nonpos.2 hω₀)
  have hPow₁ : a*N^(ω₁-1) = a^ω₁*M^(ω₁-1) := by
    have hA : a*a^(ω₁-1) = a^ω₁ := by
      nth_rw 1 [← Real.rpow_one a]
      rw [← Real.rpow_add (show 0 < a from ha)]
      congr 1
      ring
    rw [← hMul,Real.mul_rpow ha.le hM.le,← mul_assoc,hA]
  constructor
  · calc
      (τ/2)*M^(ω₀-1) ≤ (τ/2)*N^(ω₀-1) := mul_le_mul_of_nonneg_left hPow₀ (by positivity)
      _ = (1/2)*(τ*N^(ω₀-1)) := by ring
      _ ≤ a*(τ*N^(ω₀-1)) := mul_le_mul_of_nonneg_right hab.1 (by positivity)
      _ ≤ a*t₀ := mul_le_mul_of_nonneg_left hLower ha.le
  · calc
      a*T ≤ a*(K*N^(ω₁-1)) := mul_le_mul_of_nonneg_left hUpper ha.le
      _ = K*(a*N^(ω₁-1)) := by ring
      _ = K*(a^ω₁*M^(ω₁-1)) := by rw [hPow₁]
      _ ≤ K*M^(ω₁-1) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (Real.rpow_le_one ha.le hab.2 hω₁) (by positivity)).trans_eq
          (one_mul _)) hK

/-- The short-time stability ratio is dimensionless under simultaneous
compression of both time scales. -/
theorem dysonPadded_clock_stability (n : ℕ) (T t₀ P : ℝ) :
    (dysonPaddedEnergyScale n*T)*(P/(dysonPaddedEnergyScale n*t₀)) = T*(P/t₀) := by
  have ha : dysonPaddedEnergyScale n ≠ 0 := (dysonPaddedEnergyScale_pos n).ne'
  rw [div_mul_eq_div_div_swap,mul_comm (dysonPaddedEnergyScale n) T,mul_assoc,
    ← mul_div_assoc,mul_div_cancel_left₀ _ ha]

end LevyProbe
