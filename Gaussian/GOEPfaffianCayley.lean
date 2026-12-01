module

public import Gaussian.GOEPfaffianCanonical
public import Gaussian.GOEPfaffianCongruence
public import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
public import TauCeti.LinearAlgebra.SymplecticGroup

/-! Cayley's identity for the normalized real permutation Pfaffian. -/

@[expose] public section

noncomputable section

open Equiv Matrix
open scoped BigOperators Matrix

namespace LevyProbe

variable {k : ℕ}

private def pairedSumEquiv (k : ℕ) : GOEPairedIndex k ≃ Fin k ⊕ Fin k where
  toFun p := if p.2 = 0 then Sum.inr p.1 else Sum.inl p.1
  invFun
    | Sum.inl i => (i, 1)
    | Sum.inr i => (i, 0)
  left_inv := by
    rintro ⟨i, j⟩
    fin_cases j <;> simp
  right_inv := by
    intro j
    cases j <;> simp

private theorem pairedSymplectic_eq_submatrix_J (k : ℕ) :
    (Matrix.J (Fin k) ℝ).submatrix (pairedSumEquiv k) (pairedSumEquiv k) =
      goePairedSymplectic k := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [pairedSumEquiv, Matrix.J, goePairedSymplectic, Matrix.one_apply]
  split_ifs <;> simp

private theorem goePfaffian_eq_zero_of_det_eq_zero
    (A : Matrix (GOEPairedIndex k) (GOEPairedIndex k) ℝ) (hA : Aᵀ = -A)
    (hdet : A.det = 0) : goePfaffian A = 0 := by
  obtain ⟨u, hu, hAu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  have hne : u i ≠ 0 := hi
  let v : GOEPairedIndex k → ℝ := Pi.single i (u i)⁻¹
  let P : Matrix (GOEPairedIndex k) (GOEPairedIndex k) ℝ := 1 - Matrix.vecMulVec u v
  have huv : v ⬝ᵥ u = 1 := by
    dsimp only [v]
    rw [single_dotProduct, inv_mul_cancel₀ hne]
  have hPu : P *ᵥ u = 0 := by
    dsimp only [P]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, huv]
    simp
  have hPdet : P.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu, hPu⟩
  have hAP : A * P = A := by
    dsimp only [P]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, hAu]
    simp
  have hPA : Pᵀ * A = A := by
    have h := congrArg Matrix.transpose hAP
    simpa [Matrix.transpose_mul, hA] using h
  have h := goePfaffian_congruence A P
  rw [hPA, hAP, hPdet, zero_mul] at h
  exact h

/-- Cayley's identity over the reals, including the singular and empty cases. -/
theorem goePfaffian_sq_eq_det
    (A : Matrix (GOEPairedIndex k) (GOEPairedIndex k) ℝ) (hA : Aᵀ = -A) :
    goePfaffian A ^ 2 = A.det := by
  by_cases hdet : A.det = 0
  · simp [goePfaffian_eq_zero_of_det_eq_zero A hA hdet, hdet]
  let B := Matrix.toBilin' A
  have hskew (i j : GOEPairedIndex k) : A j i = -A i j := by
    simpa using congrArg (fun M : Matrix (GOEPairedIndex k) (GOEPairedIndex k) ℝ => M i j) hA
  have hdiag (i : GOEPairedIndex k) : A i i = 0 := by linarith [hskew i i]
  have halt : B.IsAlt := by
    intro x
    rw [show B = Matrix.toBilin' A from rfl, Matrix.toBilin'_apply, ← Finset.sum_product']
    refine Finset.sum_ninvolution Prod.swap (fun p => ?_) (fun p hp hswap => ?_) (by simp)
      Prod.swap_swap
    · simp only [Prod.fst_swap, Prod.snd_swap, hskew p.1 p.2]
      ring
    · obtain ⟨i, j⟩ := p
      obtain rfl : i = j := congrArg Prod.fst hswap.symm
      simp [hdiag] at hp
  obtain ⟨m, b, hb⟩ := halt.exists_basis_toMatrix_eq_J
    (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hdet)
  let e := Pi.basisFun ℝ (GOEPairedIndex k)
  have hmk : m = k := by
    have h := Fintype.card_congr (b.indexEquiv e)
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod] at h
    omega
  subst m
  let c := b.reindex (pairedSumEquiv k).symm
  have hcanon : LinearMap.BilinForm.toMatrix c B = goePairedSymplectic k := by
    rw [← pairedSymplectic_eq_submatrix_J, ← hb]
    ext i j
    simp [c, LinearMap.BilinForm.toMatrix_apply]
  let P := e.toMatrix c
  have hgram : Pᵀ * A * P = goePairedSymplectic k := by
    calc
      Pᵀ * A * P = LinearMap.BilinForm.toMatrix c B := by
        rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix e c B]
        simp only [P, e, B, LinearMap.BilinForm.toMatrix_basisFun,
          LinearMap.BilinForm.toMatrix'_toBilin']
      _ = _ := hcanon
  have hpf := goePfaffian_congruence A P
  rw [hgram, goePfaffian_pairedSymplectic] at hpf
  have hpd : P.det ≠ 0 := by
    have hu : IsUnit (e.det c) := e.isUnit_det c
    rw [Module.Basis.det_apply] at hu
    exact hu.ne_zero
  have hc : (goePairedSymplectic k).det = 1 := by
    rw [← pairedSymplectic_eq_submatrix_J, Matrix.det_submatrix_equiv_self, Matrix.det_J]
  have hsq : P.det ^ 2 * A.det = 1 := by
    calc
      P.det ^ 2 * A.det = (Pᵀ * A * P).det := by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        ring
      _ = 1 := by rw [hgram, hc]
  apply mul_left_cancel₀ (pow_ne_zero 2 hpd)
  calc
    P.det ^ 2 * goePfaffian A ^ 2 = (P.det * goePfaffian A) ^ 2 := by ring
    _ = 1 := by rw [← hpf, one_pow]
    _ = P.det ^ 2 * A.det := hsq.symm

end LevyProbe
