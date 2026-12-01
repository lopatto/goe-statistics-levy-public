module

public import Gaussian.ShortRangeBracketGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Starting-time comparison noise at the scale of the integrated drift error. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- At the auxiliary starting time the two-time martingale budget is
already no larger than the integrated drift scale when `N s₁ ≥ 1`.
The original concentration coefficient multiplies this estimate. -/
theorem inv_mul_sqrt_shortRangeBracketBudget_start_le {N s₀ s₁ : ℝ}
    (hN : 0 < N) (h₀ : 0 < s₀) (h₁ : 0 < s₁) (hNs : 1 ≤ N * s₁) :
    N⁻¹ * Real.sqrt (shortRangeBracketBudget s₀ s₁ s₁) ≤ 1 / (s₁ * Real.sqrt (N * s₀)) := by
  have hBudget := (shortRangeBracketBudget_pos h₀ h₁ le_rfl).le
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hBudget,div_pow,one_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ N * s₀)]
  rw [shortRangeBracketBudget,sub_self,zero_add,← two_mul,one_div]
  simp only [inv_pow]
  rw [← mul_inv, ← mul_inv]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (N * s₁) * (s₁^2 * (N * s₀)) := le_mul_of_one_le_left (by positivity) hNs
    _ = N^2 * s₁^3 * s₀ := by ring
    _ ≤ _ := by nlinarith only [show 0 ≤ N^2 * s₁^3 * s₀ by positivity]

end LevyProbe
