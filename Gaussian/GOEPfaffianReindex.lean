module

public import Gaussian.GOEPfaffian

/-! Under simultaneous permutation of rows and columns, the Pfaffian picks up the
sign of the permutation. -/

@[expose] public section

noncomputable section

open Equiv Matrix
open scoped BigOperators

namespace LevyProbe

/-- Permuting both indices of the Pfaffian multiplies it by the permutation sign. -/
theorem goePfaffian_submatrix_perm {k : ℕ}
    (A : Matrix (GOEPairedIndex k) (GOEPairedIndex k) ℝ) (σ : Perm (GOEPairedIndex k)) :
    goePfaffian (A.submatrix σ σ) = ((σ.sign : ℤ) : ℝ) * goePfaffian A := by
  let s (τ : Perm (GOEPairedIndex k)) : ℝ := ((τ.sign : ℤ) : ℝ)
  let T (τ : Perm (GOEPairedIndex k)) := s τ * ∏ i : Fin k, A (τ (i, 0)) (τ (i, 1))
  have hsign (τ : Perm (GOEPairedIndex k)) : s σ * s (σ * τ) = s τ := by
    have h : s σ * s σ = 1 := by
      dsimp [s]
      exact_mod_cast Int.units_coe_mul_self (Perm.sign σ)
    have hm : s (σ * τ) = s σ * s τ := by simp [s, map_mul]
    rw [hm, ← mul_assoc, h, one_mul]
  have hsum :
      (∑ τ : Perm (GOEPairedIndex k), s τ * ∏ i : Fin k,
        (A.submatrix σ σ) (τ (i, 0)) (τ (i, 1))) = s σ * ∑ τ, T τ := by
    rw [← Equiv.sum_comp (Equiv.mulLeft σ) T, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    change _ = s σ * (s (σ * τ) * ∏ i : Fin k, A (σ (τ (i, 0))) (σ (τ (i, 1))))
    rw [← mul_assoc, hsign]
    rfl
  unfold goePfaffian
  rw [hsum]
  change _ * (s σ * ∑ τ, T τ) = s σ * (_ * ∑ τ, T τ)
  rw [mul_left_comm]

end LevyProbe
