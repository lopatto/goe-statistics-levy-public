module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! Differentials of the scalar exponential factor in the short-range weighted energy. -/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace LevyProbe

/-- The first derivative of the squared finite-speed weight. -/
theorem shortRange_expCutoff_hasDerivAt {ψ : ℝ → ℝ} {ν x : ℝ}
    (hψ : DifferentiableAt ℝ ψ x) :
    HasDerivAt (fun y => Real.exp (ν * ψ y))
      (Real.exp (ν * ψ x) * (ν * deriv ψ x)) x :=
  (hψ.hasDerivAt.const_mul ν).exp

/-- The second derivative of the squared finite-speed weight is the first derivative of the
cutoff squared, scaled by `ν²`, plus the curvature of the cutoff scaled by `ν`. -/
theorem shortRange_expCutoff_deriv_hasDerivAt {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (ν x : ℝ) :
    HasDerivAt (deriv fun y => Real.exp (ν * ψ y))
      (Real.exp (ν * ψ x) * (ν^2 * (deriv ψ x)^2 + ν * deriv (deriv ψ) x)) x := by
  have hp (y : ℝ) := shortRange_expCutoff_hasDerivAt (ν := ν)
    (hψ.differentiable (by norm_num) y)
  have hEq : (deriv fun y => Real.exp (ν * ψ y)) =
      fun y => Real.exp (ν * ψ y) * (ν * deriv ψ y) := funext fun y => (hp y).deriv
  have hψd : ContDiff ℝ 1 (deriv ψ) := ContDiff.deriv' (show ContDiff ℝ (1 + 1) ψ from hψ)
  have hψ' : DifferentiableAt ℝ (deriv ψ) x := hψd.differentiable (by norm_num) x
  rw [hEq]
  convert (hp x).mul (hψ'.hasDerivAt.const_mul ν) using 1
  ring

/-- Exact decomposition of a weighted amplitude increment. The last term is a product of
an amplitude variation and a weight variation, so it vanishes under the mesh limit. -/
theorem shortRange_weightedSquare_step {v w g h : ℝ} :
    h * w^2 - g * v^2 =
      g * (2 * v * (w-v) + (w-v)^2) + v^2 * (h-g) + (w^2-v^2) * (h-g) := by
  ring

end LevyProbe
