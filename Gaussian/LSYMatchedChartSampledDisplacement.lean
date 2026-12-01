module

public import Gaussian.LSYActualNativeInitialDisplacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two sampled starts are close on the matched normalized central chart. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- For any chart dimension, including the enlarged interpolating array,
the two time-zero rigidity errors and the matched center and slope give
the microscopic initial displacement throughout the central core. -/
theorem abs_lsyMatchedChart_sampled_displacement_le
    {n : ℕ} {lo hi i₀ : Fin n} {ψ : ℝ → ℝ → ℝ}
    {t₀ l L B₁ B₂ ρ₀ τ ω₀ ω β ξ : ℝ}
    (hChart : LSYMixedInterpolationChartData lo hi i₀ ψ t₀ l L B₁ B₂ ρ₀)
    (hτ : 0 < τ) (hB₁ : 0 ≤ B₁) (hExponent : 2*ω ≤ ω₀)
    (hClock : τ*(n:ℝ)^(ω₀-1) ≤ t₀) (hξ : 0 ≤ ξ) (hβ : β ≤ ξ)
    (hCenter : (i₀:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ)) {i : Fin n}
    (hi : (i:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ)) (hNear : |(i:ℝ)-(i₀:ℝ)| ≤ (n:ℝ)^ω)
    {x y : ℝ} (hX : |x-ψ 1 i| ≤ (n:ℝ)^(β-1)) (hY : |y-ψ 0 i| ≤ (n:ℝ)^(β-1)) :
    |x-y| ≤ (2+2*B₁/τ)*(n:ℝ)^(ξ-1) := by
  let N := (n:ℝ)
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr (Nat.zero_lt_of_lt i₀.isLt)
  have hPower : N^(β-1) ≤ N^(ξ-1) :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (sub_le_sub_right hβ 1)
  have hTaylor := abs_lsyMatchedChart_endpoints_sub_le_of_source_clock hChart hτ hB₁
    hExponent hClock hCenter hi hNear
  have hGrid : (2*B₁/τ)/N ≤ (2*B₁/τ)*N^(ξ-1) := by
    rw [div_eq_mul_inv (2*B₁/τ) N,← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hξ])) (by positivity)
  have hTriangle := (abs_sub_le x (ψ 1 i) y).trans
    (add_le_add le_rfl (abs_sub_le (ψ 1 i) (ψ 0 i) y))
  rw [abs_sub_comm (ψ 0 i) y] at hTriangle
  exact hTriangle.trans ((add_le_add (hX.trans hPower) (add_le_add (hTaylor.trans hGrid)
    (hY.trans hPower))).trans_eq (by ring))

end LevyProbe
