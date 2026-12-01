module

public import Comparison.SiteTestDerivative
import Comparison.ScalarTaylor

/-! The two scalar Taylor remainders in the single-site comparison. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- The two Taylor remainders in the site expansion use the same fourth
derivative cap. -/
theorem abs_siteTaylor_remainders_of_fourth_bound
    {H : ℝ → ℝ} (hH : ContDiff ℝ (4 : ℕ) H) (s₀ s : ℝ) {Q : ℝ} (hQ : 0 ≤ Q)
    (hfour : ∀ t ∈ uIcc s₀ s, |iteratedDeriv 4 H t| ≤ Q) :
    |deriv H s - (deriv H s₀ + (s-s₀)*iteratedDeriv 2 H s₀ +
      ((s-s₀)^2/2)*iteratedDeriv 3 H s₀)| ≤ Q*|s-s₀|^3/6 ∧
    |iteratedDeriv 2 H s - (iteratedDeriv 2 H s₀ + (s-s₀)*iteratedDeriv 3 H s₀)| ≤
      Q*|s-s₀|^2/2 := by
  have h₁ := abs_iteratedDeriv_taylor_remainder (n := 2) (m := 1) hH s₀ s hQ hfour
  have h₂ := abs_iteratedDeriv_taylor_remainder (n := 1) (m := 2) hH s₀ s hQ hfour
  constructor
  · norm_num [Finset.sum_range_succ] at h₁ ⊢
    exact h₁
  · norm_num [Finset.sum_range_succ] at h₂ ⊢
    exact h₂

/-- `Proofm1`, `rureplace2`: the first site derivative is expanded to degree
two and the second to degree one. A fourth derivative bound controls both
remainders. -/
theorem siteTest_taylor_remainders {n m : ℕ} (x : UpperEntries n) (k : UpperIndex n)
    (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
    (hη : ∀ a, η a ≠ 0) (s₀ s : ℝ) {B L : ℝ} (hB : 1 ≤ B) (hL : 0 ≤ L)
    {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ 4 F)
    (hG : ∀ t ∈ uIcc s₀ s, ∀ a u v,
      ‖resolventEntry (addAtSite x k t) u v (E a) (η a)‖ ≤ B)
    (hTest : ∀ t ∈ uIcc s₀ s, ∀ p ≤ 4,
      ‖iteratedFDeriv ℝ p F (projectedSiteCoordinates x k E η proj i j t)‖ ≤ L) :
    let H := F ∘ projectedSiteCoordinates x k E η proj i j
    let Q := 24 * L * (48 * B^2)^4
    |deriv H s - (deriv H s₀ + (s-s₀)*iteratedDeriv 2 H s₀ +
      ((s-s₀)^2/2)*iteratedDeriv 3 H s₀)| ≤ Q*|s-s₀|^3/6 ∧
    |iteratedDeriv 2 H s - (iteratedDeriv 2 H s₀ + (s-s₀)*iteratedDeriv 3 H s₀)| ≤
      Q*|s-s₀|^2/2 := by
  intro H Q
  have hH : ContDiff ℝ (4 : ℕ) H :=
    hF.comp (contDiff_infty.mp (contDiff_projectedSiteCoordinates x k E η proj i j hη) 4)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hfour (t : ℝ) (ht : t ∈ uIcc s₀ s) : |iteratedDeriv 4 H t| ≤ Q := by
    rw [← Real.norm_eq_abs]
    have h := norm_iteratedDeriv_siteTest_le x k E η proj i j hη 4 t hB (hG t ht) hF (hTest t ht)
    simpa [H, Q, Nat.factorial, show (2 : ℝ) * 24 = 48 by norm_num] using h
  exact abs_siteTaylor_remainders_of_fourth_bound hH s₀ s hQ hfour

end LevyProbe
