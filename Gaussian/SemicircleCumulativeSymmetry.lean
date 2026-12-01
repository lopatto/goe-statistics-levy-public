module

public import Gaussian.SemicircleCenterSpacing

/-! Negative and positive semicircle quantiles use the same central offset. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- Reflection exchanges the lower and upper semicircle masses. -/
theorem semicircleCumulativeMass_neg (x : ℝ) :
    semicircleCumulativeMass (-x) = 1-semicircleCumulativeMass x := by
  let f := fun y : ℝ => semicircleCumulativeMass (-y)+semicircleCumulativeMass y
  have hDer (y : ℝ) : HasDerivAt f 0 y := by
    have h := (hasDerivAt_semicircleCumulativeMass (-y)).comp y ((hasDerivAt_id y).neg)
    have hEven : semicircleDensity (-y) = semicircleDensity y := by
      simp only [semicircleDensity,neg_sq]
    simpa only [f,Function.comp_apply,hEven,mul_neg,mul_one,neg_add_cancel] using
      h.fun_add (hasDerivAt_semicircleCumulativeMass y)
  have hConst : ∀ y, f y = f 0 := by
    intro y
    exact is_const_of_deriv_eq_zero (fun z => (hDer z).differentiableAt) (fun z => (hDer z).deriv) y 0
  have h := hConst x
  simp only [f,neg_zero,semicircleCumulativeMass_zero] at h
  linarith only [h]

end LevyProbe
