module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Integrating the interpolation derivative to the endpoints

Comparison with the derivative of arcsine absorbs the integrable singularity
at parameter one. Continuity on the closed interval includes the endpoints.
-/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- `derivativeestimate`: a derivative majorized by the arcsine derivative
controls the endpoint differences of the interpolation. -/
theorem abs_sub_le_arcsin_of_hasDerivAt {f f' : ℝ → ℝ} {C : ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hderiv : ∀ γ ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' γ) γ)
    (hbound : ∀ γ ∈ Ioo (0 : ℝ) 1, |f' γ| ≤ C / Real.sqrt (1-γ^2))
    {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) : |f γ - f 0| ≤ C * Real.arcsin γ := by
  let g := fun t : ℝ => C * Real.arcsin t
  have hg : ContinuousOn g (Icc (0 : ℝ) 1) :=
    (continuous_const.mul Real.continuous_arcsin).continuousOn
  have hg' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt g (C / Real.sqrt (1-t^2)) t := by
    have ht₁ : t ≠ -1 := by linarith [ht.1]
    simpa [g, div_eq_mul_inv] using (Real.hasDerivAt_arcsin ht₁ ht.2.ne).const_mul C
  have hplus : MonotoneOn (fun t => g t + f t) (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hg.add hf)
    · rw [interior_Icc]
      exact fun t ht => ((hg' t ht).add (hderiv t ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [((hg' t ht).add (hderiv t ht)).deriv]
      linarith [(abs_le.mp (hbound t ht)).1]
  have hminus : MonotoneOn (fun t => g t - f t) (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hg.sub hf)
    · rw [interior_Icc]
      exact fun t ht => ((hg' t ht).sub (hderiv t ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [((hg' t ht).sub (hderiv t ht)).deriv]
      linarith [(abs_le.mp (hbound t ht)).2]
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hgp : g 0 + f 0 ≤ g γ + f γ := hplus hzero hγ hγ.1
  have hgm : g 0 - f 0 ≤ g γ - f γ := hminus hzero hγ hγ.1
  have hg₀ : g 0 = 0 := by simp [g]
  exact abs_le.mpr ⟨by change -g γ ≤ _; linarith, by change _ ≤ g γ; linarith⟩

/-- `gvcompare`: the integrated derivative bound is uniform through parameter one. -/
theorem abs_sub_le_pi_of_hasDerivAt {f f' : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hderiv : ∀ γ ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' γ) γ)
    (hbound : ∀ γ ∈ Ioo (0 : ℝ) 1, |f' γ| ≤ C / Real.sqrt (1-γ^2))
    {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) : |f γ - f 0| ≤ C * (Real.pi / 2) :=
  (abs_sub_le_arcsin_of_hasDerivAt hf hderiv hbound hγ).trans
    (mul_le_mul_of_nonneg_left (Real.arcsin_le_pi_div_two γ) hC)

end LevyProbe
