module

public import Gaussian.ShortRangeComparisonPaths
import Mathlib.Tactic.Ring

/-! Local curvature and gradient norm inputs for the exact Itô drift. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace LevyProbe

/-- The core pointwise Hessian envelope controls the normalized Itô
Hessian term by its curvature mass. The second Itô term uses the core
gradient supremum times its `L¹` mass. -/
theorem shortRangeComparison_ito_masses_le_of_core {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ShortRangeComparisonPaths Ω ι) (t : ℝ) (ω : Ω) (core : Finset ι) (C : ι → ℝ)
    {scale value curvatureMass grad gradMass hessTail gradTail : ℝ} (hScale : 0 ≤ scale)
    (hValue : 0 ≤ value) (hGrad : 0 ≤ grad)
    (hC : ∀ i ∈ core, |p.hess t ω i| ≤ C i)
    (hVC : ∀ i ∈ core, |p.diff t ω i| ≤ value) (hGC : ∀ i ∈ core, |p.grad t ω i| ≤ grad)
    (hCMass : scale * (∑ i ∈ core, C i) ≤ curvatureMass)
    (hGMass : scale * (∑ i ∈ core, |p.grad t ω i|) ≤ gradMass)
    (hHTail : scale * (∑ i ∈ Finset.univ \ core, |p.diff t ω i| * |p.hess t ω i|) ≤ hessTail)
    (hGTail : scale * (∑ i ∈ Finset.univ \ core, (p.grad t ω i)^2) ≤ gradTail) :
    scale * (∑ i, |p.diff t ω i| * |p.hess t ω i|) ≤ value * curvatureMass + hessTail ∧
    scale * (∑ i, (p.grad t ω i)^2) ≤ grad * gradMass + gradTail := by
  have hH : scale * (∑ i ∈ core, |p.diff t ω i| * |p.hess t ω i|) ≤ value * curvatureMass := by
    calc
      _ ≤ scale * (∑ i ∈ core, value * C i) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
        mul_le_mul (hVC i hi) (hC i hi) (abs_nonneg _) hValue) hScale
      _ = value * (scale * (∑ i ∈ core, C i)) := by rw [← Finset.mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCMass hValue
  have hG : scale * (∑ i ∈ core, (p.grad t ω i)^2) ≤ grad * gradMass := by
    calc
      _ ≤ scale * (∑ i ∈ core, grad * |p.grad t ω i|) := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) hScale
        rw [← sq_abs, pow_two]
        exact mul_le_mul_of_nonneg_right (hGC i hi) (abs_nonneg _)
      _ = grad * (scale * (∑ i ∈ core, |p.grad t ω i|)) := by rw [← Finset.mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hGMass hGrad
  constructor
  · rw [← Finset.sum_sdiff (Finset.subset_univ core), mul_add]
    exact (add_le_add hHTail hH).trans_eq (add_comm _ _)
  · rw [← Finset.sum_sdiff (Finset.subset_univ core), mul_add]
    exact (add_le_add hGTail hG).trans_eq (add_comm _ _)

end LevyProbe
