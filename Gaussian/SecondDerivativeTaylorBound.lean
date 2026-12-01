module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-! A quadratic remainder from uniform first and second derivatives on a real interval. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- A bound on the second derivative controls the first-order Taylor
remainder, with no continuity assumption on the second derivative. -/
theorem abs_sub_linear_le_mul_sq_of_second_derivative
    {f df ddf : ℝ → ℝ} {lo hi E x M : ℝ}
    (hE : E ∈ Icc lo hi) (hx : x ∈ Icc lo hi) (hM : 0 ≤ M)
    (hf : ∀ y ∈ Icc lo hi, HasDerivAt f (df y) y)
    (hdf : ∀ y ∈ Icc lo hi, HasDerivAt df (ddf y) y)
    (hB : ∀ y ∈ Icc lo hi, |ddf y| ≤ M) :
    |f x-f E-df E*(x-E)| ≤ M*|x-E|^2 := by
  have hDerivativeBound {y : ℝ} (hy : y ∈ Icc lo hi) :
      |df y-df E| ≤ M*|y-E| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hdf t ht).hasDerivWithinAt)
      (fun t ht => by simpa only [Real.norm_eq_abs] using hB t ht)
      (convex_Icc lo hi) hE hy
    simpa only [Real.norm_eq_abs] using h
  let g := fun y => f y-f E-df E*(y-E)
  have hSub : uIcc E x ⊆ Icc lo hi := uIcc_subset_Icc hE hx
  have hD (y : ℝ) (hy : y ∈ uIcc E x) :
      HasDerivWithinAt g (df y-df E) (uIcc E x) y := by
    have hLinear := ((hasDerivAt_id y).sub_const E).const_mul (df E)
    have h := ((hf y (hSub hy)).sub_const (f E)).sub hLinear
    have he : ((fun y => f y-f E)-(fun y => df E*(id y-E))) = g := by
      funext y
      rfl
    rw [he] at h
    simpa only [mul_one] using h.hasDerivWithinAt (s := uIcc E x)
  have hNorm (y : ℝ) (hy : y ∈ uIcc E x) : ‖df y-df E‖ ≤ M*|x-E| := by
    rw [Real.norm_eq_abs]
    exact (hDerivativeBound (hSub hy)).trans
      (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hy) hM)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hNorm
    (by rw [uIcc]; exact convex_Icc _ _) left_mem_uIcc right_mem_uIcc
  have hG : g E = 0 := by simp [g]
  simp only [hG,sub_zero,Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

end LevyProbe
