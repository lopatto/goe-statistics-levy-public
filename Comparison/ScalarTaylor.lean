module

public import Mathlib.Analysis.Calculus.Taylor

/-! Finite real Taylor estimates for derivatives of a one-site observable. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

private theorem iteratedDeriv_nested (f : ℝ → ℝ) (j l : ℕ) :
    iteratedDeriv j (iteratedDeriv l f) = iteratedDeriv (j+l) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

/-- `Proofm1`: Taylor after any fixed number of site derivatives. The signed
increment appears in the polynomial and only its magnitude in the remainder. -/
theorem abs_iteratedDeriv_taylor_remainder {n m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (n+1+m : ℕ) f) (x₀ x : ℝ) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ y ∈ uIcc x₀ x, |iteratedDeriv (n+1+m) f y| ≤ B) :
    |iteratedDeriv m f x - ∑ j ∈ Finset.range (n+1),
      ((x-x₀)^j / (j.factorial : ℝ)) * iteratedDeriv (j+m) f x₀| ≤
      B * |x-x₀|^(n+1) / ((n+1).factorial : ℝ) := by
  let g := iteratedDeriv m f
  have hg : ContDiff ℝ (n+1 : ℕ) g := by
    rw [show g = (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) ℝ).symm ∘
        iteratedFDeriv ℝ m f from iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) ℝ).symm.contDiff.comp
      (hf.iteratedFDeriv_right (by exact_mod_cast (le_rfl : n+1+m ≤ n+1+m)))
  by_cases hx : x₀ = x
  · subst x
    have hsum : (∑ j ∈ Finset.range (n+1), ((x₀-x₀)^j / (j.factorial : ℝ)) *
        iteratedDeriv (j+m) f x₀) = iteratedDeriv m f x₀ := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj
        simp [zero_pow hj]
      · simp
    rw [hsum, sub_self, abs_zero]
    positivity
  · obtain ⟨y, hy, hRest⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx hg.contDiffOn
    have hPoly : taylorWithinEval g n (uIcc x₀ x) x₀ x =
        ∑ j ∈ Finset.range (n+1), ((x-x₀)^j / (j.factorial : ℝ)) *
          iteratedDeriv (j+m) f x₀ := by
      rw [taylor_within_apply]
      apply Finset.sum_congr rfl
      intro j hj
      have hd : ContDiff ℝ j g :=
        hg.of_le (by exact_mod_cast Nat.le_of_lt (Finset.mem_range.mp hj))
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
        hd.contDiffAt left_mem_uIcc]
      change ((j.factorial : ℝ)⁻¹ * (x-x₀)^j) *
        iteratedDeriv j (iteratedDeriv m f) x₀ = _
      rw [iteratedDeriv_nested, div_eq_mul_inv, mul_comm ((x-x₀)^j)]
    rw [hPoly] at hRest
    change iteratedDeriv m f x - _ =
      iteratedDeriv (n+1) (iteratedDeriv m f) y * (x-x₀)^(n+1) / ((n+1).factorial : ℝ) at hRest
    rw [hRest, iteratedDeriv_nested, abs_div, abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ ((n+1).factorial : ℝ) from Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hB y (uIoo_subset_uIcc_self hy)) (by positivity))
      (Nat.cast_nonneg _)

end LevyProbe
