module

public import Gaussian.ShortRangeWeightedTaylor
import Mathlib.Tactic.Ring

/-! Predictable drift and Brownian noise extracted from a weighted energy increment. -/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace LevyProbe

/-- `universalityperturbation2`: a scalar weighted energy step consists of its drift,
two centered Brownian terms and errors that sum to zero on a vanishing mesh. Here `d` is
the drift of the amplitude, `r` is the drift of the position, `b` is the unscaled
Brownian increment, and `σ² Δ` is the variance of the scaled increment. -/
theorem abs_shortRange_weightedItoGridStep_le {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    {C₁ C₂ C₃ : ℝ} (h₃ : ∀ x : ℝ, |iteratedDeriv 3 g x| ≤ C₃)
    (v w y z d r b σ Δ : ℝ) (h₁ : |deriv g y| ≤ C₁)
    (h₂ : |deriv (deriv g) y| ≤ C₂) :
    let drift := 2*g y*v*d + v^2*(deriv g y*r + deriv (deriv g) y*σ^2/2)
    let noise := v^2*deriv g y*σ*b + (v^2*deriv (deriv g) y*σ^2/2)*(b^2-Δ)
    |g z*w^2 - g y*v^2 - drift*Δ - noise| ≤
      |g y| * (2 * |v| * |w-v-d*Δ| + (w-v)^2) + v^2 * (C₃ * |z-y|^3 / 6) +
        |w-v| * |w+v| * |g z-g y| +
        v^2 * (C₁*|z-y-σ*b-r*Δ| + (C₂/2)*|(z-y)^2-(σ*b)^2|) := by
  intro drift noise
  let T := g z*w^2 - g y*v^2 - (2*g y*v*(d*Δ) +
    v^2*(deriv g y*(z-y) + deriv (deriv g) y*(z-y)^2/2))
  let S := v^2 * (deriv g y*(z-y-σ*b-r*Δ) +
    (deriv (deriv g) y/2)*((z-y)^2-(σ*b)^2))
  have hEq : g z*w^2 - g y*v^2 - drift*Δ - noise = T + S := by
    dsimp [T, S, drift, noise]
    ring
  have hT : |T| ≤ |g y| * (2 * |v| * |w-v-d*Δ| + (w-v)^2) +
      v^2 * (C₃ * |z-y|^3 / 6) + |w-v| * |w+v| * |g z-g y| :=
    abs_shortRange_weightedSquareStep_le hg h₃ v w y z (d*Δ)
  have hS : |S| ≤ v^2 * (C₁*|z-y-σ*b-r*Δ| + (C₂/2)*|(z-y)^2-(σ*b)^2|) := by
    dsimp only [S]
    rw [abs_mul, abs_of_nonneg (sq_nonneg v)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg v)
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    exact add_le_add
      (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₂ (by norm_num)) (abs_nonneg _))
  rw [hEq]
  exact (abs_add_le _ _).trans (add_le_add hT hS)

end LevyProbe
