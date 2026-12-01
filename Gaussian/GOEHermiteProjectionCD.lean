module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder

/-! The position ladder telescopes to the Christoffel–Darboux identity
for the finite Hermite projection. -/

@[expose] public section

noncomputable section

open TauCeti
open scoped BigOperators

namespace LevyProbe

/-- The Christoffel–Darboux identity holds also on the diagonal in its
undivided form. -/
theorem sub_mul_hermiteProjection_eq_boundary (n : ℕ) (x y : ℝ) :
    (x - y) * (∑ j ∈ Finset.range n, hermiteFunction j x * hermiteFunction j y) =
      Real.sqrt ((n : ℝ) / 2) *
        (hermiteFunction n x * hermiteFunction (n - 1) y -
          hermiteFunction (n - 1) x * hermiteFunction n y) := by
  induction n with
  | zero => simp
  | succ n hn =>
    have hTerm : (x - y) * (hermiteFunction n x * hermiteFunction n y) =
        Real.sqrt (((n : ℝ) + 1) / 2) *
          (hermiteFunction (n + 1) x * hermiteFunction n y -
            hermiteFunction n x * hermiteFunction (n + 1) y) -
        Real.sqrt ((n : ℝ) / 2) *
          (hermiteFunction n x * hermiteFunction (n - 1) y -
            hermiteFunction (n - 1) x * hermiteFunction n y) := by
      calc
        _ = (x * hermiteFunction n x) * hermiteFunction n y -
            hermiteFunction n x * (y * hermiteFunction n y) := by ring
        _ = _ := by rw [mul_hermiteFunction n x, mul_hermiteFunction n y]; ring
    rw [Finset.sum_range_succ, mul_add, hn, hTerm]
    simp only [Nat.cast_succ, Nat.add_sub_cancel]
    ring

/-- Away from the diagonal, the Hermite projection is the divided
difference of its two boundary modes. -/
theorem hermiteProjection_eq_boundary_div (n : ℕ) {x y : ℝ} (hxy : x ≠ y) :
    (∑ j ∈ Finset.range n, hermiteFunction j x * hermiteFunction j y) =
      (Real.sqrt ((n : ℝ) / 2) *
        (hermiteFunction n x * hermiteFunction (n - 1) y -
          hermiteFunction (n - 1) x * hermiteFunction n y)) / (x - y) := by
  apply (eq_div_iff (sub_ne_zero.mpr hxy)).2
  rw [mul_comm]
  exact sub_mul_hermiteProjection_eq_boundary n x y

end LevyProbe
