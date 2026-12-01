module

public import Gaussian.GOESpectralTraceOverlap
public import Gaussian.ShiftHelfferWeightedTrace

/-! The exact trace linearization and its quadratic weight. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace LevyProbe

/-- The trace after subtracting a spectral linear term is the corresponding
scalar remainder averaged over the two eigenbases. -/
theorem shiftSpectralStatistic_sub_linearization_eq_overlap {n : ℕ}
    (f g : ℝ → ℝ) (x y : UpperEntries n) :
    shiftSpectralStatistic f y - shiftSpectralStatistic f x -
      (Matrix.trace (realSymmetricSpectralMultiplier x
        (fun i => Complex.ofReal (g (eigenvalue x i))) *
        (complexifiedMatrix y - complexifiedMatrix x))).re =
        ∑ i, ∑ j, (f (eigenvalue y j) - f (eigenvalue x i) -
          g (eigenvalue x i) * (eigenvalue y j - eigenvalue x i)) *
          eigenbasisOverlapSquare x y i j := by
  let A := realSymmetricSpectralMultiplier x (fun i => Complex.ofReal (g (eigenvalue x i)))
  let vx := eigenvalue x
  let vy := eigenvalue y
  let P := eigenbasisOverlapSquare x y
  have hY : (Matrix.trace (A * complexifiedMatrix y)).re =
      ∑ i, ∑ j, g (vx i) * vy j * P i j := by
    simpa only [A, vx, vy, P, realSymmetricSpectralMultiplier_eigenvalue] using
      re_trace_mul_realSymmetricSpectralMultiplier_overlap x y (fun i => g (vx i)) vy
  have hX : (Matrix.trace (A * complexifiedMatrix x)).re = ∑ i, g (vx i) * vx i := by
    rw [← realSymmetricSpectralMultiplier_eigenvalue x]
    simp only [A, realSymmetricSpectralMultiplier_mul, trace_realSymmetricSpectralMultiplier,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, vx]
  have hLin : (Matrix.trace (A * (complexifiedMatrix y - complexifiedMatrix x))).re =
      ∑ i, ∑ j, (g (vx i) * (vy j - vx i)) * P i j := by
    rw [mul_sub, Matrix.trace_sub, Complex.sub_re, hY, hX]
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [show (∑ i, ∑ j, (g (vx i) * vx i) * P i j) = ∑ i, g (vx i) * vx i from
      sum_right_mul_eigenbasisOverlapSquare x y (fun i => g (vx i) * vx i)]
  change (∑ j, f (vy j)) - (∑ i, f (vx i)) -
    (Matrix.trace (A * (complexifiedMatrix y - complexifiedMatrix x))).re =
    ∑ i, ∑ j, (f (vy j) - f (vx i) - g (vx i) * (vy j - vx i)) * P i j
  rw [hLin]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [show (∑ i, ∑ j, f (vy j) * P i j) = ∑ j, f (vy j) from
    sum_left_mul_eigenbasisOverlapSquare x y (fun j => f (vy j)),
    show (∑ i, ∑ j, f (vx i) * P i j) = ∑ i, f (vx i) from
    sum_right_mul_eigenbasisOverlapSquare x y (fun i => f (vx i))]

private theorem re_trace_complexifiedMatrix_square_eq_sum {n : ℕ} (w : UpperEntries n) :
    (Matrix.trace (complexifiedMatrix w * complexifiedMatrix w)).re = ∑ i, eigenvalue w i ^ 2 := by
  rw [← realSymmetricSpectralMultiplier_eigenvalue w, realSymmetricSpectralMultiplier_mul,
    trace_realSymmetricSpectralMultiplier]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, pow_two]

private theorem re_trace_complexifiedMatrix_mul_eq_overlap {n : ℕ} (x y : UpperEntries n) :
    (Matrix.trace (complexifiedMatrix x * complexifiedMatrix y)).re =
      ∑ i, ∑ j, eigenvalue x i * eigenvalue y j * eigenbasisOverlapSquare x y i j := by
  simpa only [realSymmetricSpectralMultiplier_eigenvalue] using
    re_trace_mul_realSymmetricSpectralMultiplier_overlap x y (eigenvalue x) (eigenvalue y)

private theorem symmetricFill_comm_entry {n : ℕ} (w : UpperEntries n) (i j : Fin n) :
    symmetricFill w j i = symmetricFill w i j := by
  simp [symmetricFill, min_comm, max_comm]

private theorem re_trace_complexifiedDifference_square_eq_sum {n : ℕ} (x y : UpperEntries n) :
    (Matrix.trace ((complexifiedMatrix y - complexifiedMatrix x) *
      (complexifiedMatrix y - complexifiedMatrix x))).re =
      ∑ i, ∑ j, (symmetricFill y i j - symmetricFill x i j)^2 := by
  change (∑ i, ∑ j,
    (((symmetricFill y i j : ℂ) - (symmetricFill x i j : ℂ)) *
      ((symmetricFill y j i : ℂ) - (symmetricFill x j i : ℂ)))).re = _
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [symmetricFill_comm_entry y i j, symmetricFill_comm_entry x i j]
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_self, zero_mul, sub_zero, pow_two]

/-- The sum of the squared eigenvalue differences weighted by the overlaps
is exactly the sum of the squared differences of the matrix entries. -/
theorem sum_eigenvalue_gap_sq_mul_overlap_eq_sum_matrixDifference_sq {n : ℕ}
    (x y : UpperEntries n) :
    (∑ i, ∑ j, (eigenvalue y j - eigenvalue x i)^2 * eigenbasisOverlapSquare x y i j) =
      ∑ i, ∑ j, (symmetricFill y i j - symmetricFill x i j)^2 := by
  let A := complexifiedMatrix x
  let B := complexifiedMatrix y
  let vx := eigenvalue x
  let vy := eigenvalue y
  let P := eigenbasisOverlapSquare x y
  rw [← re_trace_complexifiedDifference_square_eq_sum]
  change (∑ i, ∑ j, (vy j - vx i)^2 * P i j) = (Matrix.trace ((B - A) * (B - A))).re
  have hMat : (B - A) * (B - A) = (B * B - B * A) - (A * B - A * A) := by
    rw [sub_mul, mul_sub, mul_sub]
  have hPoint (i j : Fin n) : (vy j - vx i)^2 * P i j =
      (vy j)^2 * P i j + (vx i)^2 * P i j - 2 * (vx i * vy j * P i j) := by ring
  have hCross : (∑ i, ∑ j, 2 * (vx i * vy j * P i j)) =
      2 * ∑ i, ∑ j, vx i * vy j * P i j := by simp only [Finset.mul_sum]
  simp_rw [hPoint, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hCross, hMat]
  simp only [Matrix.trace_sub, Complex.sub_re]
  rw [show (∑ i, ∑ j, (vy j)^2 * P i j) = ∑ j, (vy j)^2 from
      sum_left_mul_eigenbasisOverlapSquare x y (fun j => (vy j)^2),
    show (∑ i, ∑ j, (vx i)^2 * P i j) = ∑ i, (vx i)^2 from
      sum_right_mul_eigenbasisOverlapSquare x y (fun i => (vx i)^2),
    Matrix.trace_mul_comm B A]
  dsimp only [A, B, vx, vy, P]
  rw [re_trace_complexifiedMatrix_square_eq_sum, re_trace_complexifiedMatrix_square_eq_sum,
    re_trace_complexifiedMatrix_mul_eq_overlap]
  ring

end LevyProbe
