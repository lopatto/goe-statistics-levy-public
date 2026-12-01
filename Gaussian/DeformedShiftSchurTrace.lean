module

public import Gaussian.DeformedRowConcentration

/-! The exact deletion identity for the deformed GOE characteristic equation
in LSY v4 (6.34). -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace LevyProbe

/-- The quadratic deleted-column response of the resolvent trace. -/
def deformedShiftSchurTraceResponse {n : ℕ} (w : UpperEntries n)
    (i : Fin n) (E η : ℝ) : ℂ :=
  ∑ j : {a : Fin n // a ≠ i},
    ((minorResolvent w i E η *ᵥ fun k => complexifiedMatrix w k i) j)^2

/-- The difference of the full and deleted traces is diagonal Green's
function times one plus the quadratic deleted-column response. -/
theorem traceResolvent_sub_normalizedMinor_eq_schurTraceResponse
    {n : ℕ} (w : UpperEntries n) (i : Fin n) (E : ℝ)
    {η : ℝ} (hη : 0 < η) :
    (n : ℂ) * (traceResolvent w E η - normalizedMinorResolventTrace w i E η) =
      diagonalResolvent w i E η * (1 + deformedShiftSchurTraceResponse w i E η) := by
  classical
  let r := diagonalResolvent w i E η
  let Q (j : {a : Fin n // a ≠ i}) :=
    (minorResolvent w i E η *ᵥ fun k => complexifiedMatrix w k i) j
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hN : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr : r ≠ 0 := by
    intro h
    have hpos := diagonalResolvent_im_pos w i E η hη
    change 0 < r.im at hpos
    rw [h, Complex.zero_im] at hpos
    exact lt_irrefl _ hpos
  have hSub (j : {a : Fin n // a ≠ i}) : diagonalResolvent w j E η -
      minorResolvent w i E η j j = r * (Q j)^2 := by
    rw [minorResolvent_apply_eq_sub w i j j E η hη]
    change resolventEntry w j j E η -
      (resolventEntry w j j E η -
        resolventEntry w j i E η * r⁻¹ * resolventEntry w i j E η) = _
    rw [sub_sub_cancel, resolventEntry_symmetric w i j E η,
      resolventEntry_column_eq_minor_mulVec w i j E η hη.ne']
    change (-r * Q j) * r⁻¹ * (-r * Q j) = _
    field_simp [hr]
  change (n : ℂ) * (((∑ j, diagonalResolvent w j E η) / (n : ℂ)) -
    ((∑ j, minorResolvent w i E η j j) / (n : ℂ))) = r * (1 + ∑ j, Q j^2)
  rw [← sub_div, mul_div_cancel₀ _ hN, Fintype.sum_eq_add_sum_subtype_ne _ i,
    add_sub_assoc, ← Finset.sum_sub_distrib]
  simp_rw [hSub]
  rw [← Finset.mul_sum, mul_add, mul_one]

end LevyProbe
