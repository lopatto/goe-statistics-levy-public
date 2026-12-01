module

public import Local.BulkMinorPowerMean

/-! Trace normalization for the first diagonal moment. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- `xy12`: exchangeability identifies the first diagonal moment with the rotated trace mean. -/
theorem integral_removedLawAtCutoff_rotatedDiagonal_eq_rotatedTraceMean {α : ℝ}
    (p : RemovalCutoff α) (law : EntryLaw α) {n : ℕ} (i : Fin n)
    (E η : ℝ) (hη : 0 < η) :
    (∫ x, -Complex.I*diagonalResolvent x i E η ∂removedLawAtCutoff p law n) =
      -Complex.I*(∫ x, traceResolvent x E η ∂removedLawAtCutoff p law n) := by
  have hAvg := integral_removedLawAtCutoff_shiftedPower_eq_avg p law i E η 1 hη zero_le_one
  simp only [shiftedPower, Complex.ofReal_zero, add_zero, Complex.ofReal_one,
    Complex.cpow_one] at hAvg
  rw [hAvg]
  have h (x : UpperEntries n) : shiftedPowerDiagonalAverage x E η 1 0 =
      -Complex.I*traceResolvent x E η := by
    unfold shiftedPowerDiagonalAverage shiftedPower traceResolvent
    simp only [Complex.ofReal_zero, add_zero, Complex.ofReal_one, Complex.cpow_one,
      ← Finset.mul_sum, mul_div_assoc]
  simp_rw [h, integral_const_mul]

theorem bulkDiagonalPowerMean_one_eq_rotatedTraceMean {α : ℝ}
    (p : Cutoffs α) (law : EntryLaw α) {n : ℕ} (i : Fin n)
    (E η : ℝ) (hη : 0 < η) :
    bulkDiagonalPowerMean p law i E η 1 =
      -Complex.I*(∫ x, traceResolvent x E η ∂removedLaw p law n) := by
  simpa only [bulkDiagonalPowerMean, shiftedPower, Complex.ofReal_zero, add_zero,
    Complex.ofReal_one, Complex.cpow_one, removedLawAtCutoff_project] using
    integral_removedLawAtCutoff_rotatedDiagonal_eq_rotatedTraceMean p.toRemovalCutoff law i E η hη

end LevyProbe
