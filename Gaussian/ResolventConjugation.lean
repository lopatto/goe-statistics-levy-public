module

public import Gaussian.CoordinateResolvent
public import Gaussian.GOEFlow
public import Comparison.ResolventVariation
import Local.Resolvent

/-! Transport of the isotropic observable from a deterministic diagonal start. -/

@[expose] public section
noncomputable section

open Set
open scoped BigOperators Matrix

namespace LevyProbe

private theorem transpose_mul_orthogonal {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ)ᵀ*(U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  exact Unitary.coe_star_mul_self U

private theorem orthogonal_mul_transpose {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ)*(U : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
  mul_eq_one_comm.mpr (transpose_mul_orthogonal U)

/-- The deterministic direction in the orthogonal coordinate frame. -/
def orthogonalDirection {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) (q : Fin n → ℝ) :
    Fin n → ℝ := (U : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ q

/-- Orthogonal change of basis preserves the normalization of the direction. -/
theorem sum_sq_orthogonalDirection {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) (q : Fin n → ℝ) :
    (∑ i, (orthogonalDirection U q i)^2) = ∑ i, (q i)^2 := by
  let A := (U : Matrix (Fin n) (Fin n) ℝ)
  simp only [pow_two,orthogonalDirection]
  change (Aᵀ *ᵥ q) ⬝ᵥ (Aᵀ *ᵥ q) = q ⬝ᵥ q
  rw [Matrix.dotProduct_transpose_mulVec A, Matrix.mulVec_mulVec,
    orthogonal_mul_transpose U, Matrix.one_mulVec]

/-- `gijt1`: the full finite resolvent respects the same orthogonal conjugation
as the matrix. -/
theorem spectralResolvent_orthogonalConjugation {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : UpperEntries n) (E η : ℝ) (hη : η ≠ 0) :
    let V := Complex.ofRealHom.mapMatrix (U : Matrix (Fin n) (Fin n) ℝ)
    spectralResolvent (orthogonalConjugation U x) E η = V*spectralResolvent x E η*Vᵀ := by
  intro V
  let A := (U : Matrix (Fin n) (Fin n) ℝ)
  have hT : Complex.ofRealHom.mapMatrix Aᵀ = Vᵀ := by ext i j; rfl
  have ht : Vᵀ*V = 1 := by
    rw [← hT,show V = Complex.ofRealHom.mapMatrix A from rfl, ← map_mul, transpose_mul_orthogonal U,map_one]
  have hu := mul_eq_one_comm.mp ht
  let z : ℂ := (E:ℂ)+(η:ℂ)*Complex.I
  have hShiftForm (y : UpperEntries n) : shiftedMatrix y E η = complexifiedMatrix y-z • 1 := by
    rw [Matrix.smul_one_eq_diagonal]
    rfl
  have hConj : complexifiedMatrix (orthogonalConjugation U x) = V*complexifiedMatrix x*Vᵀ := by
    unfold complexifiedMatrix
    rw [symmetricFill_orthogonalConjugation,map_mul,map_mul,show (U : Matrix (Fin n) (Fin n) ℝ)ᵀ = Aᵀ from rfl,hT]
  have hShift : shiftedMatrix (orthogonalConjugation U x) E η = V*shiftedMatrix x E η*Vᵀ := by
    rw [hShiftForm (orthogonalConjugation U x),hShiftForm x,hConj,mul_sub,sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,mul_one,hu]
  let R := spectralResolvent x E η
  let R' := spectralResolvent (orthogonalConjugation U x) E η
  have hInv : shiftedMatrix x E η*R = 1 := shiftedMatrix_mul_resolvent x E η hη
  have hInv' : R'*shiftedMatrix (orthogonalConjugation U x) E η = 1 :=
    mul_eq_one_comm.mp (shiftedMatrix_mul_resolvent (orthogonalConjugation U x) E η hη)
  have hCand : shiftedMatrix (orthogonalConjugation U x) E η*(V*R*Vᵀ) = 1 := by
    rw [hShift]
    calc
      _ = V*shiftedMatrix x E η*(Vᵀ*V)*R*Vᵀ := by noncomm_ring
      _ = V*(shiftedMatrix x E η*R)*Vᵀ := by rw [ht,mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hInv,mul_one,hu]
  calc
    R' = R'*(shiftedMatrix (orthogonalConjugation U x) E η*(V*R*Vᵀ)) := by rw [hCand,mul_one]
    _ = (R'*shiftedMatrix (orthogonalConjugation U x) E η)*(V*R*Vᵀ) := (mul_assoc ..).symm
    _ = _ := by rw [hInv',one_mul]

private theorem directionalResolvent_eq_dotProduct {n : ℕ} (x : UpperEntries n)
    (E η : ℝ) (q : Fin n → ℝ) :
    directionalResolvent x E η q =
      (fun i => (q i : ℂ)) ⬝ᵥ spectralResolvent x E η *ᵥ (fun i => (q i : ℂ)) := by
  simp only [directionalResolvent,dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc,spectralResolvent,Matrix.of_apply]

/-- `gijt1`: rotating the matrix and then testing a fixed direction is exactly
testing its pullback in the original matrix. -/
theorem directionalResolvent_orthogonalConjugation {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : UpperEntries n) (E η : ℝ) (hη : η ≠ 0) (q : Fin n → ℝ) :
    directionalResolvent (orthogonalConjugation U x) E η q =
      directionalResolvent x E η (orthogonalDirection U q) := by
  let V := Complex.ofRealHom.mapMatrix (U : Matrix (Fin n) (Fin n) ℝ)
  let w (i : Fin n) := (q i : ℂ)
  have hw : Vᵀ *ᵥ w = fun i => (orthogonalDirection U q i : ℂ) := by
    funext i
    simp only [V,w,orthogonalDirection,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
      RingHom.mapMatrix_apply,Matrix.map_apply,Complex.ofReal_sum,Complex.ofReal_mul]
    rfl
  rw [directionalResolvent_eq_dotProduct,directionalResolvent_eq_dotProduct,
    spectralResolvent_orthogonalConjugation U x E η hη]
  change w ⬝ᵥ (V*spectralResolvent x E η*Vᵀ) *ᵥ w = _
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    ← Matrix.mulVec_mulVec, hw]

/-- `mgi`: regularity of a deterministic start is unchanged by diagonalization. -/
theorem regularAt_diagonalEigenvalues {n : ℕ} {x : UpperEntries n} {E r low high A : ℝ}
    (h : RegularAt x E r low high A) : RegularAt (diagonalEntries (eigenvalue x)) E r low high A := by
  rcases h with ⟨hA,hN,hReg⟩
  refine ⟨hA,?_,fun u η hu => ?_⟩
  · have hnorm := norm_symmetricFill_orthogonalConjugation (symmetricFill_isHermitian x).eigenvectorUnitary
      (diagonalEntries (eigenvalue x))
    rw [orthogonalConjugation_diagonalEigenvalues] at hnorm
    rwa [← hnorm]
  · rw [traceResolvent_diagonalEigenvalues]
    exact hReg u η hu

/-- `mgi`: the comparison characteristic depends only on the initial eigenvalues. -/
theorem subordinatePoint_diagonalEigenvalues {n : ℕ} (hn : 0 < n) (x : UpperEntries n)
    {s E η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) :
    subordinatePoint (diagonalEntries (eigenvalue x)) s E η = subordinatePoint x s E η := by
  let d := diagonalEntries (eigenvalue x)
  have hd : SubordinationAt x s E η (freeStieltjes d s E η) := by
    have h := freeStieltjes_isSubordination hn d (E := E) hs hη
    unfold SubordinationAt at h ⊢
    rw [traceResolvent_diagonalEigenvalues] at h
    exact h
  have hFree : freeStieltjes d s E η = freeStieltjes x s E η :=
    (existsUnique_subordinationAt hn x (E := E) hs hη).unique hd
      (freeStieltjes_isSubordination hn x (E := E) hs hη)
  unfold subordinatePoint
  rw [show diagonalEntries (eigenvalue x) = d from rfl,hFree]

end LevyProbe
