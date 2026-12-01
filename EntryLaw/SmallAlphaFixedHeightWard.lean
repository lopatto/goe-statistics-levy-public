module

public import Local.Resolvent
public import EntryLaw.CoupledPairs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A one-site lower bound on the imaginary diagonal at positive height. -/

@[expose] public section
noncomputable section

open scoped Matrix

namespace LevyProbe

/-- Ward and Cauchy--Schwarz give a lower bound from the squared shifted row norm. -/
theorem height_le_rowNormSq_mul_im_diagonalResolvent {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E η : ℝ) (hη : 0 < η) :
    η ≤ (∑ j, ‖shiftedMatrix x E η i j‖^2)*(diagonalResolvent x i E η).im := by
  have hM := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i i) (shiftedMatrix_mul_resolvent x E η hη.ne')
  change (∑ j, shiftedMatrix x E η i j*resolventEntry x j i E η) = (1 : Matrix (Fin n) (Fin n) ℂ) i i at hM
  rw [Matrix.one_apply_eq] at hM
  simp_rw [resolventEntry_symmetric x _ i E η] at hM
  have hA : 1 ≤ ∑ j, ‖shiftedMatrix x E η i j‖*‖resolventEntry x i j E η‖ := by
    have h := norm_sum_le (Finset.univ : Finset (Fin n)) (fun j => shiftedMatrix x E η i j*resolventEntry x i j E η)
    simpa only [hM,norm_one,norm_mul] using h
  have hB := pow_le_pow_left₀ zero_le_one hA 2
  rw [one_pow] at hB
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun j => ‖shiftedMatrix x E η i j‖) (fun j => ‖resolventEntry x i j E η‖)
  have h := hB.trans hCS
  rw [resolventEntry_ward x i E η hη.ne'] at h
  have h' := (le_div_iff₀ hη).mp (show 1 ≤
    ((∑ j, ‖shiftedMatrix x E η i j‖^2)*(diagonalResolvent x i E η).im)/η by
      simpa only [mul_div_assoc] using h)
  simpa only [one_mul] using h'

private theorem symmetricFill_rowUpperIndex {n : ℕ} (x : UpperEntries n) (i j : Fin n) :
    symmetricFill x i j = x (rowUpperIndex i j) := by
  rfl

/-- The unshifted row square sum and the spectral parameter control the same lower bound. -/
theorem height_le_rowSquares_mul_im_diagonalResolvent {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E η : ℝ) (hη : 0 < η) :
    η ≤ (2*((∑ j : Fin n, (x (rowUpperIndex i j))^2)+‖(E:ℂ)+(η:ℂ)*Complex.I‖^2)) *
      (diagonalResolvent x i E η).im := by
  let z : ℂ := (E:ℂ)+(η:ℂ)*Complex.I
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun _ => z)
  have hPoint (j : Fin n) : ‖shiftedMatrix x E η i j‖^2 ≤
      2*((x (rowUpperIndex i j))^2+‖D i j‖^2) := by
    have hEq : shiftedMatrix x E η i j = ((x (rowUpperIndex i j) : ℝ) : ℂ)-D i j := by
      change ((symmetricFill x i j : ℝ) : ℂ)-D i j = _
      rw [symmetricFill_rowUpperIndex]
    rw [hEq]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ((x (rowUpperIndex i j) : ℝ) : ℂ) (D i j)) 2
    rw [Complex.norm_real,Real.norm_eq_abs] at h
    refine h.trans ?_
    nlinarith [sq_nonneg (|x (rowUpperIndex i j)|-‖D i j‖),sq_abs (x (rowUpperIndex i j))]
  have hD : (∑ j, ‖D i j‖^2) = ‖z‖^2 := by
    have hEq (j : Fin n) : ‖D i j‖^2 = if i=j then ‖z‖^2 else 0 := by
      by_cases h : i=j <;> simp [D,h]
    simp_rw [hEq]
    simp
  have hSum : (∑ j, ‖shiftedMatrix x E η i j‖^2) ≤
      2*((∑ j : Fin n, (x (rowUpperIndex i j))^2)+‖z‖^2) := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hPoint j
    rw [← Finset.mul_sum,Finset.sum_add_distrib,hD] at h
    exact h
  exact (height_le_rowNormSq_mul_im_diagonalResolvent x i E η hη).trans
    (mul_le_mul_of_nonneg_right hSum (diagonalResolvent_im_pos x i E η hη).le)

end LevyProbe
