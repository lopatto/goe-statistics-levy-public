module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! Taylor estimates using the second derivative only along a short particle gap. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- `universalityperturbation2`: the first-derivative difference and the
first-order Taylor remainder have the same local second derivative
bound, multiplied by the corresponding powers of the gap. -/
theorem shortRange_local_taylor {f g h : ℝ → ℝ} {x y M : ℝ}
    (hf : ∀ r ∈ uIcc x y, HasDerivAt f (g r) r)
    (hg : ∀ r ∈ uIcc x y, HasDerivAt g (h r) r)
    (hM : ∀ r ∈ uIcc x y, |h r| ≤ M) :
    |g y - g x| ≤ M * |y - x| ∧
      |f y - f x - g x * (y - x)| ≤ M * (y - x)^2 := by
  have hx : x ∈ uIcc x y := left_mem_uIcc
  have hy : y ∈ uIcc x y := right_mem_uIcc
  have hMNonneg : 0 ≤ M := (abs_nonneg (h x)).trans (hM x hx)
  have hGrad (r : ℝ) (hr : r ∈ uIcc x y) : |g r - g x| ≤ M * |r - x| := by
    have hBound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := h) (C := M) (fun r hr => (hg r hr).hasDerivWithinAt)
      (fun r hr => by simpa only [Real.norm_eq_abs] using hM r hr) (convex_uIcc x y) hx hr
    simpa only [Real.norm_eq_abs] using hBound
  refine ⟨hGrad y hy, ?_⟩
  let R (r : ℝ) := f r - g x * r
  have hR (r : ℝ) (hr : r ∈ uIcc x y) : HasDerivAt R (g r - g x) r := by
    simpa only [R, id_eq, mul_one] using (hf r hr).fun_sub ((hasDerivAt_id r).const_mul (g x))
  have hBound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := R) (f' := fun r => g r - g x) (C := M * |y - x|)
    (fun r hr => (hR r hr).hasDerivWithinAt) (fun r hr => by
      rw [Real.norm_eq_abs]
      exact (hGrad r hr).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hr) hMNonneg))
    (convex_uIcc x y) hx hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← pow_two, sq_abs] at hBound
  convert hBound using 2
  simp only [R]
  ring

end LevyProbe
