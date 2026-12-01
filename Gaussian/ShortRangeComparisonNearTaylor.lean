module

public import Gaussian.ShortRangeComparisonReciprocalMask
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! Hessian control on the full near-edge segment bounds both Taylor errors. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- Bounding the second derivative on the whole segment also bounds
the first-derivative difference and the linear Taylor remainder. -/
theorem abs_shortRange_nearTaylor_le_of_hessian {f g H : ℝ → ℝ} {x y C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ u ∈ uIcc x y, HasDerivAt f (g u) u)
    (hG : ∀ u ∈ uIcc x y, HasDerivAt g (H u) u)
    (hH : ∀ u ∈ uIcc x y, |H u| ≤ C) :
    |g y-g x| ≤ C*|y-x| ∧ |f y-f x-g x*(y-x)| ≤ C*(y-x)^2 := by
  have hNear (u : ℝ) (hu : u ∈ uIcc x y) : |g u-g x| ≤ C*|u-x| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => (hG v hv).hasDerivWithinAt)
      (fun v hv => by simpa only [Real.norm_eq_abs] using hH v hv)
      (convex_uIcc x y) left_mem_uIcc hu
    simpa only [Real.norm_eq_abs] using h
  let remainder (u : ℝ) := f u-f x-g x*(u-x)
  have hR (u : ℝ) (hu : u ∈ uIcc x y) : HasDerivAt remainder (g u-g x) u := by
    have hL : HasDerivAt (fun q => g x*(q-x)) (g x) u := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id u).sub_const x).const_mul (g x)
    exact ((hF u hu).sub_const (f x)).sub hL
  have hRBound (u : ℝ) (hu : u ∈ uIcc x y) : ‖g u-g x‖ ≤ C*|y-x| := by
    rw [Real.norm_eq_abs]
    exact (hNear u hu).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hu) hC)
  have hAt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hR u hu).hasDerivWithinAt) hRBound (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  have hZero : remainder x = 0 := by simp [remainder]
  refine ⟨hNear y right_mem_uIcc,?_⟩
  rw [hZero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,mul_assoc,← pow_two,sq_abs] at hAt
  exact hAt

/-- The two bounded near-edge terms in the signed weighted generator
proceed through the actual reciprocal gap of the smaller mask. -/
theorem shortRangeIndexInverseGap_nearTaylor_bounds {n left right radius : ℕ} {z : Fin n → ℝ} {i j : Fin n}
    (hGap : shortRangeIndexInverseGap left right radius z i j ≠ 0)
    {f g H : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ u ∈ uIcc (z i) (z j), HasDerivAt f (g u) u)
    (hG : ∀ u ∈ uIcc (z i) (z j), HasDerivAt g (H u) u)
    (hH : ∀ u ∈ uIcc (z i) (z j), |H u| ≤ C) :
    |(g (z i)-g (z j))*shortRangeIndexInverseGap left right radius z i j| ≤ C ∧
    |f (z j)-f (z i)+g (z i)*(z i-z j)| ≤ C*(z i-z j)^2 := by
  obtain ⟨hg,hf⟩ := abs_shortRange_nearTaylor_le_of_hessian hC hF hG hH
  have hIG : |z i-z j| * |shortRangeIndexInverseGap left right radius z i j| = 1 := by
    rw [mul_comm,← abs_mul,shortRangeIndexInverseGap_mul_gap hGap,abs_one]
  constructor
  · rw [abs_mul,abs_sub_comm (g (z i)) (g (z j))]
    refine (mul_le_mul_of_nonneg_right hg (abs_nonneg _)).trans_eq ?_
    rw [abs_sub_comm (z j) (z i),mul_assoc,hIG,mul_one]
  · rw [show f (z j)-f (z i)+g (z i)*(z i-z j) = f (z j)-f (z i)-g (z i)*(z j-z i) by ring,
      show (z i-z j)^2 = (z j-z i)^2 by ring]
    exact hf

end LevyProbe
