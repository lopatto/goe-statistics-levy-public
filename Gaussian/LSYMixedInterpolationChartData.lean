module

public import Gaussian.MatchedChartCenterSlope

/-! The smoothly matched initial reference chart from the actual interpolation construction. -/

@[expose] public section

open Set

namespace LevyProbe

/-- The actual clamped chart retains its smooth local derivatives and
the exact slope from the common central density. -/
structure LSYMixedInterpolationChartData {n : ℕ} (lo hi i₀ : Fin n)
    (ψ : ℝ → ℝ → ℝ) (t₀ l L B₁ B₂ ρ₀ : ℝ) : Prop where
  jointContinuous : Continuous (fun u : ℝ×ℝ => ψ u.1 u.2)
  center : ∀ α ∈ Icc 0 1, ψ α i₀ = 0 ∧ HasDerivAt (ψ α) (((n : ℝ)*ρ₀)⁻¹) i₀
  chart : ∀ α ∈ Icc 0 1, StrictMonoOn (ψ α) (Icc (lo : ℝ) (hi : ℝ)) ∧
    (∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∀ y ∈ Icc (lo : ℝ) (hi : ℝ),
      |ψ α x-ψ α y| ≤ (L/(n : ℝ))*|x-y|) ∧
    ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), DifferentiableAt ℝ (ψ α) x ∧
      DifferentiableAt ℝ (deriv (ψ α)) x ∧ DifferentiableAt ℝ (deriv (deriv (ψ α))) x ∧
      deriv (ψ α) x ∈ Icc (l/(n : ℝ)) (L/(n : ℝ)) ∧
      |deriv (deriv (ψ α)) x| ≤ B₁/((n : ℝ)^2*t₀) ∧
      |deriv (deriv (deriv (ψ α))) x| ≤ B₂/((n : ℝ)^3*t₀^2)

end LevyProbe
