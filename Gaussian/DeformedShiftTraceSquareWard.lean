module

public import Gaussian.DeformedShiftSignedRowCubic

/-! The complex trace square paired with the centered cavity term in the
signed Schur cubic is bounded by the same Ward density. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace LevyProbe

/-- The complex trace square is dominated by the actual Ward trace
divided by the spectral height on either half-plane. -/
theorem norm_trace_square_minorResolvent_le_abs_im_normalizedTrace
    {n : ℕ} (w : UpperEntries n) (i : Fin n) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    ‖(minorResolvent w i E η*minorResolvent w i E η).trace‖ ≤
      (n : ℝ)*|(normalizedMinorResolventTrace w i E η).im|/|η| := by
  let G := minorResolvent w i E η
  let J := {j : Fin n // j ≠ i}
  have hSym (j k : J) : G k j = G j k :=
    congrArg (fun M : Matrix J J ℂ => M j k) (transpose_minorResolvent_eq_self_of_ne w i E hη)
  calc
    _ ≤ ∑ j, ∑ k, ‖G j k‖*‖G k j‖ := by
      change ‖(G*G).trace‖ ≤ _
      unfold Matrix.trace Matrix.diag
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      simpa only [Matrix.mul_apply,norm_mul] using norm_sum_le Finset.univ (fun k => G j k*G k j)
    _ = squaredFrobenius G := by
      simp only [squaredFrobenius,pow_two]
      exact Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun k _ => by rw [hSym j k]))
    _ = _ := squaredFrobenius_minorResolvent_eq_abs_im_normalizedTrace w i E hη

end LevyProbe
