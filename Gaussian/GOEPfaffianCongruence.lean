module

public import Gaussian.GOEPfaffian
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! The Pfaffian of a bilinear Gram matrix as a top alternating form. -/

@[expose] public section

noncomputable section

open Equiv Matrix
open scoped BigOperators Matrix

namespace LevyProbe

variable {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

private def pairedLinearMap (B : LinearMap.BilinForm ℝ V) (v : GOEPairedIndex k → V)
    (c : GOEPairedIndex k) : V →ₗ[ℝ] ℝ :=
  if c.2 = 0 then B.flip (v (c.1, 1)) else B (v (c.1, 0))

private theorem pairedProduct_update [DecidableEq (GOEPairedIndex k)] (B : LinearMap.BilinForm ℝ V) (v : GOEPairedIndex k → V)
    (c : GOEPairedIndex k) (x : V) :
    (∏ i : Fin k, B (Function.update v c x (i, 0)) (Function.update v c x (i, 1))) =
      pairedLinearMap B v c x * ∏ i ∈ Finset.univ.erase c.1, B (v (i, 0)) (v (i, 1)) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c.1)]
  congr 1
  · rcases c with ⟨i, j⟩
    fin_cases j <;> simp [pairedLinearMap]
  · apply Finset.prod_congr rfl
    intro i hi
    have h : i ≠ c.1 := (Finset.mem_erase.mp hi).1
    rw [Function.update_of_ne (fun he => h (congrArg Prod.fst he)),
      Function.update_of_ne (fun he => h (congrArg Prod.fst he))]

private def pairedProduct (B : LinearMap.BilinForm ℝ V) :
    (GOEPairedIndex k → V) →ₘₗ[ℝ] ℝ where
  toFun v := ∏ i : Fin k, B (v (i, 0)) (v (i, 1))
  map_update_add' v c x y := by
    simp only [pairedProduct_update, map_add, add_mul]
  map_update_smul' v c a x := by
    simp only [pairedProduct_update, map_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]

/-- The normalized alternating power of a bilinear form evaluates to the Pfaffian
of its matrix on the supplied tuple. -/
private def goePfaffianAlternating (B : LinearMap.BilinForm ℝ V) :
    V [⋀^GOEPairedIndex k]→ₗ[ℝ] ℝ :=
  ((2 : ℝ) ^ k * (k.factorial : ℝ))⁻¹ • (pairedProduct B).alternatization

private theorem goePfaffianAlternating_apply (B : LinearMap.BilinForm ℝ V)
    (v : GOEPairedIndex k → V) :
    goePfaffianAlternating B v = goePfaffian (Matrix.of fun i j => B (v i) (v j)) := by
  simp only [goePfaffianAlternating, goePfaffian, smul_apply,
    MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
    pairedProduct, MultilinearMap.coe_mk, Matrix.of_apply,
    smul_eq_mul, Units.smul_def, zsmul_eq_mul]

/-- Congruence of the permutation Pfaffian under every real change-of-basis matrix.
The identity holds even for a singular change-of-basis matrix. -/
theorem goePfaffian_congruence (A P : Matrix (GOEPairedIndex k) (GOEPairedIndex k) ℝ) :
    goePfaffian (Pᵀ * A * P) = P.det * goePfaffian A := by
  let B := Matrix.toBilin' A
  let e := Pi.basisFun ℝ (GOEPairedIndex k)
  let v : GOEPairedIndex k → GOEPairedIndex k → ℝ := fun i j => P j i
  have hA : (Matrix.of fun i j => B (e i) (e j)) = A := by
    ext i j
    change B (e i) (e j) = A i j
    have h := LinearMap.BilinForm.toMatrix'_toBilin' A
    have he := congrArg (fun M : Matrix (GOEPairedIndex k) (GOEPairedIndex k) ℝ => M i j) h
    simpa only [LinearMap.BilinForm.toMatrix'_apply, Pi.basisFun_apply, B, e] using he
  have hP : (Matrix.of fun i j => B (v i) (v j)) = Pᵀ * A * P := by
    ext i j
    change Matrix.toBilin' A (v i) (v j) = _
    rw [Matrix.toBilin'_apply', Matrix.mul_apply, ← dotProduct]
    change v i ⬝ᵥ A *ᵥ v j = ((Pᵀ * A) i) ⬝ᵥ v j
    rw [dotProduct_mulVec]
    rfl
  have hv : e.det v = P.det := by
    rw [Module.Basis.det_apply]
    congr 1
  have h := congrArg (fun F : (GOEPairedIndex k → ℝ) [⋀^GOEPairedIndex k]→ₗ[ℝ] ℝ => F v)
    ((goePfaffianAlternating B).eq_smul_basis_det e)
  simp only [smul_apply, goePfaffianAlternating_apply, hA, hP, hv, smul_eq_mul] at h
  rw [h, mul_comm]

end LevyProbe
