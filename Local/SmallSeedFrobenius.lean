module

public import Comparison.ResolventVariation
public import Local.Resolvent
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-! A size-independent resolvent perturbation estimate in squared Hilbert–Schmidt norm. -/

@[expose] public section
noncomputable section

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace LevyProbe

/-- The squared Hilbert–Schmidt norm without changing the matrix operator norm instance. -/
def squaredFrobenius {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖^2

theorem squaredFrobenius_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ squaredFrobenius A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem squaredFrobenius_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : squaredFrobenius Aᴴ = squaredFrobenius A := by
  simp only [squaredFrobenius,Matrix.conjTranspose_apply,norm_star]
  exact Finset.sum_comm

/-- The left Hilbert–Schmidt ideal bound follows by summing the operator-norm
bound on each column. -/
theorem squaredFrobenius_mul_left {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] (A : Matrix m n ℂ) (B : Matrix n k ℂ) :
    squaredFrobenius (A*B) ≤ ‖A‖^2*squaredFrobenius B := by
  unfold squaredFrobenius
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖B i j‖^2), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let v : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm (fun i => B i j)
  let w : EuclideanSpace ℂ m := (EuclideanSpace.equiv m ℂ).symm (A *ᵥ v)
  have h : ‖w‖ ≤ ‖A‖*‖v‖ := Matrix.l2_opNorm_mulVec A v
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at hsq
  change (∑ i, ‖(A *ᵥ fun t => B t j) i‖^2) ≤ ‖A‖^2*(∑ i, ‖B i j‖^2) at hsq
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hsq

/-- The right Hilbert–Schmidt ideal bound follows by taking adjoints. -/
theorem squaredFrobenius_mul_right {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (A : Matrix m n ℂ) (B : Matrix n k ℂ) :
    squaredFrobenius (A*B) ≤ ‖B‖^2*squaredFrobenius A := by
  simpa only [← Matrix.conjTranspose_mul, squaredFrobenius_conjTranspose,
    Matrix.l2_opNorm_conjTranspose] using squaredFrobenius_mul_left Bᴴ Aᴴ

/-- The positive-height resolvent has operator norm at most the reciprocal height. -/
theorem opNorm_spectralResolvent_le {n : ℕ} (x : UpperEntries n) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ‖spectralResolvent x E η‖ ≤ η⁻¹ := by
  let z : ℂ := (E:ℂ)+(η:ℂ)*Complex.I
  have hz : z.im = η := by simp [z,Complex.mul_im]
  have h : spectralResolvent x E η = (complexifiedMatrix x-z • 1)⁻¹ := by
    ext i j
    exact resolventEntry_eq_inv_sub_scalar x i j E η hη.ne'
  rw [h]
  have hh := (complexifiedMatrix_isHermitian x).l2_opNorm_inv_sub_smul_one_le
    (show RCLike.im z ≠ 0 by change z.im ≠ 0; rw [hz]; exact hη.ne')
  change ‖(complexifiedMatrix x-z • 1)⁻¹‖ ≤ |z.im|⁻¹ at hh
  simpa only [hz,abs_of_pos hη] using hh

/-- `localsmallalpha`: the resolvent difference on the full diagonal is bounded
by the Hilbert–Schmidt entry perturbation, with no dimension loss. -/
theorem sum_sq_diagonalResolvent_sub_le {n : ℕ} (x y : UpperEntries n)
    (E : ℝ) {η : ℝ} (hη : 0 < η) :
    (∑ i, ‖diagonalResolvent x i E η-diagonalResolvent y i E η‖^2) ≤
      η⁻¹^4*(∑ i, ∑ j, ((symmetricFill x) i j-(symmetricFill y) i j)^2) := by
  let R := spectralResolvent x E η
  let S := spectralResolvent y E η
  let D := shiftedMatrix y E η-shiftedMatrix x E η
  have hD : squaredFrobenius D = ∑ i, ∑ j, ((symmetricFill x) i j-(symmetricFill y) i j)^2 := by
    unfold squaredFrobenius
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change ‖(shiftedMatrix y E η-shiftedMatrix x E η) i j‖^2 = _
    rw [shiftedMatrix_sub_apply_same_parameter,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    ring
  have hDiag : (∑ i, ‖diagonalResolvent x i E η-diagonalResolvent y i E η‖^2) ≤
      squaredFrobenius (R-S) := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum (f := fun j => ‖(R-S) i j‖^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hR : ‖R‖ ≤ η⁻¹ := opNorm_spectralResolvent_le x E hη
  have hS : ‖S‖ ≤ η⁻¹ := opNorm_spectralResolvent_le y E hη
  calc
    _ ≤ squaredFrobenius (R-S) := hDiag
    _ = squaredFrobenius (R*D*S) := congrArg squaredFrobenius (spectralResolvent_sub x y E E hη hη)
    _ ≤ ‖S‖^2*(‖R‖^2*squaredFrobenius D) :=
      (squaredFrobenius_mul_right (R*D) S).trans (mul_le_mul_of_nonneg_left
        (squaredFrobenius_mul_left R D) (sq_nonneg _))
    _ ≤ η⁻¹^2*(η⁻¹^2*squaredFrobenius D) := by
      apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hS 2)
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hR 2) (squaredFrobenius_nonneg D)
      · exact mul_nonneg (sq_nonneg _) (squaredFrobenius_nonneg D)
      · exact sq_nonneg _
    _ = _ := by rw [← mul_assoc, ← pow_add, hD]

end LevyProbe
