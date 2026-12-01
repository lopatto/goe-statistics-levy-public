module

public import Gaussian.ShortRangeWeightDifferentials
public import TauCeti.Analysis.Calculus.Taylor.Basic
import Mathlib.Tactic.Ring

/-! The one-step Taylor bound for a weighted amplitude in the finite-speed proof. -/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace LevyProbe

/-- `universalityperturbation2`: the error after the amplitude linear term and the
position quadratic term consists of the original two remainders, the amplitude square
and the weight-amplitude cross term. This holds for every real increment. -/
theorem abs_shortRange_weightedSquareTaylorError_le
    (v w g h a b D Z : ℝ) :
    |h*w^2 - g*v^2 - (2*g*v*D + v^2*(a*Z + b*Z^2/2))| ≤
      |g| * (2 * |v| * |w-v-D| + (w-v)^2) +
        v^2 * |h-g-a*Z-b*Z^2/2| +
        |w-v| * |w+v| * |h-g| := by
  have hDecomp : h*w^2 - g*v^2 - (2*g*v*D + v^2*(a*Z + b*Z^2/2)) =
      g * (2*v*(w-v-D) + (w-v)^2) + v^2*(h-g-a*Z-b*Z^2/2) +
        ((w-v)*(w+v))*(h-g) := by
    rw [shortRange_weightedSquare_step]
    ring
  rw [hDecomp]
  calc
    _ ≤ |g * (2*v*(w-v-D) + (w-v)^2) + v^2*(h-g-a*Z-b*Z^2/2)| +
        |((w-v)*(w+v))*(h-g)| := abs_add_le _ _
    _ ≤ (|g * (2*v*(w-v-D) + (w-v)^2)| + |v^2*(h-g-a*Z-b*Z^2/2)|) +
        |((w-v)*(w+v))*(h-g)| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by
      have hAmp : |2*v*(w-v-D) + (w-v)^2| ≤ 2 * |v| * |w-v-D| + (w-v)^2 := by
        have h := abs_add_le (2*v*(w-v-D)) ((w-v)^2)
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (w-v)),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
        exact h
      simp only [abs_mul, abs_of_nonneg (sq_nonneg v)]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hAmp (abs_nonneg _)) le_rfl) le_rfl

/-- `universalityperturbation2`: the spatial part of the one-step weighted energy
has a cubic error whenever the third derivative of the squared weight is bounded. -/
theorem abs_shortRange_weightedSquareStep_le {g : ℝ → ℝ}
    (hg : ContDiff ℝ 3 g) {M : ℝ} (hM : ∀ x : ℝ, |iteratedDeriv 3 g x| ≤ M)
    (v w y z D : ℝ) :
    |g z*w^2 - g y*v^2 - (2*g y*v*D +
      v^2*(deriv g y*(z-y) + deriv (deriv g) y*(z-y)^2/2))| ≤
      |g y| * (2 * |v| * |w-v-D| + (w-v)^2) + v^2 * (M * |z-y|^3 / 6) +
      |w-v| * |w+v| * |g z-g y| := by
  have hT := TauCeti.abs_sub_taylorWithinEval_le (n := 2) (x₀ := y) (x := z)
    (fun x _ => hg.contDiffAt) (fun x _ => hM x)
  rw [TauCeti.taylorWithinEval_univ_two] at hT
  have hTE : g z - g y - deriv g y * (z-y) - deriv (deriv g) y * (z-y)^2 / 2 =
      g z - (g y + deriv g y * (z-y) + 1 / 2 * deriv (deriv g) y * (z-y)^2) := by ring
  rw [← hTE] at hT
  have hT' : |g z - g y - deriv g y * (z-y) - deriv (deriv g) y * (z-y)^2 / 2| ≤
      M * |z-y|^3 / 6 := by norm_num [Nat.factorial] at hT ⊢; exact hT
  exact (abs_shortRange_weightedSquareTaylorError_le v w (g y) (g z)
    (deriv g y) (deriv (deriv g) y) D (z-y)).trans
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hT' (sq_nonneg _))) le_rfl)

end LevyProbe
