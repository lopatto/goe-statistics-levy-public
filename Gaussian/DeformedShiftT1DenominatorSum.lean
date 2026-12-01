module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The sitewise T1 errors retain the actual reciprocal powers when
summed over all diagonal coordinates. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- The native inverse powers give the exact separate denominator factors
after summation of the T1 covariance error. -/
theorem sum_deformedShift_T1_site_bounds_le
    {n : ℕ} (hn : 0 < n) (A : Fin n → ℂ) (r : Fin n → ℝ)
    {t x q c L M : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (hL : 0 < L) (hM : 0 ≤ M)
    (hWard : ∀ k : ℕ, (∑ j, ‖(A j)⁻¹‖^(k+2))/(n : ℝ) ≤ M/L^(k+1))
    (hSite : ∀ j, r j ≤ (t/‖A j‖^2)*x+q/‖A j‖^3+c/‖A j‖^4) :
    (∑ j, r j) ≤ (n : ℝ)*M*(t*x/L+q/L^2+c/L^3) := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hS₂ : (∑ j, ‖(A j)⁻¹‖^2) ≤ (n : ℝ)*M/L := by
    have h := (div_le_iff₀ hN).1 (hWard 0)
    exact h.trans_eq (by simp only [zero_add,pow_one]; ring)
  have hS₃ : (∑ j, ‖(A j)⁻¹‖^3) ≤ (n : ℝ)*M/L^2 := by
    exact ((div_le_iff₀ hN).1 (hWard 1)).trans_eq (by ring)
  have hS₄ : (∑ j, ‖(A j)⁻¹‖^4) ≤ (n : ℝ)*M/L^3 := by
    exact ((div_le_iff₀ hN).1 (hWard 2)).trans_eq (by ring)
  have hSite' (j : Fin n) : r j ≤ (t*x)*‖(A j)⁻¹‖^2+q*‖(A j)⁻¹‖^3+c*‖(A j)⁻¹‖^4 := by
    refine (hSite j).trans_eq ?_
    simp only [norm_inv,inv_pow,div_eq_mul_inv]
    ring
  calc
    _ ≤ ∑ j, ((t*x)*‖(A j)⁻¹‖^2+q*‖(A j)⁻¹‖^3+c*‖(A j)⁻¹‖^4) :=
      Finset.sum_le_sum (fun j _ => hSite' j)
    _ = (t*x)*(∑ j, ‖(A j)⁻¹‖^2)+q*(∑ j, ‖(A j)⁻¹‖^3)+c*(∑ j, ‖(A j)⁻¹‖^4) := by
      simp only [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ (t*x)*((n : ℝ)*M/L)+q*((n : ℝ)*M/L^2)+c*((n : ℝ)*M/L^3) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hS₂ (mul_nonneg ht hx))
        (mul_le_mul_of_nonneg_left hS₃ hq)) (mul_le_mul_of_nonneg_left hS₄ hc)
    _ = _ := by ring

end LevyProbe
