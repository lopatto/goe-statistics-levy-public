module

public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Basic.Real.Basic

/-! Determinant expansion along a block of columns, via the exterior-power coordinates. -/

@[expose] public section

noncomputable section

open Matrix Module Set Set.powersetCard
open scoped BigOperators

namespace LevyProbe

/-- The matrix formed by appending the columns of `B` to the columns of `A`. -/
def appendColumns {ι : Type*} {m n : ℕ} (A : Matrix ι (Fin m) ℝ) (B : Matrix ι (Fin n) ℝ) :
    Matrix ι (Fin (m + n)) ℝ := Matrix.of fun i => Fin.append (A i) (B i)

private theorem minor_coord {r k : ℕ} (s : powersetCard (Fin r) k) (v : Fin k → Fin r → ℝ) :
    ((Pi.basisFun ℝ (Fin r)).exteriorPower k).coord s (exteriorPower.ιMulti ℝ k v) =
      (Matrix.of fun i j => v j (ofFinEmbEquiv.symm s i)).det := by
  rw [exteriorPower.basis_coord, exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
  congr 1

/-- Laplace's determinant expansion along all columns of the first block. -/
theorem det_appendColumns_eq_sum_complement_minors {m n : ℕ}
    (A : Matrix (Fin (m + n)) (Fin m) ℝ) (B : Matrix (Fin (m + n)) (Fin n) ℝ) :
    (appendColumns A B).det =
      ∑ I : powersetCard (Fin (m + n)) m, (((Set.powersetCard.sign I) : ℤ) : ℝ) *
        (A.submatrix (ofFinEmbEquiv.symm I) id).det *
        (B.submatrix (ofFinEmbEquiv.symm (powersetCard.compl (by simp [Nat.add_comm] : n + m = Fintype.card (Fin (m+n))) I)) id).det := by
  classical
  let r := m + n
  let b := Pi.basisFun ℝ (Fin r)
  let t : powersetCard (Fin r) r := ⟨Finset.univ, by simp⟩
  let V := (b.exteriorPower r).coord t
  let u (i : Fin m) (j : Fin r) := A j i
  let v (i : Fin n) (j : Fin r) := B j i
  let U := exteriorPower.ιMulti ℝ m u
  let W := exteriorPower.ιMulti ℝ n v
  let P := exteriorPower.wedge ℝ (Fin r → ℝ) m n
  have hcard : m + n = Fintype.card (Fin r) := by simp [r]
  have hcardSwap : n + m = Fintype.card (Fin r) := (Nat.add_comm n m).trans hcard
  have hid : (ofFinEmbEquiv.symm t : Fin r → Fin r) = id := by
    rw [ofFinEmbEquiv_symm_apply]
    exact (Finset.orderEmbOfFin_unique t.prop (fun _ => Finset.mem_univ _) strictMono_id).symm
  have htop : V (P U W) = (appendColumns A B).det := by
    have hProd : P U W = exteriorPower.ιMulti ℝ r (Fin.append u v) := by
      apply Subtype.ext
      exact ExteriorAlgebra.ιMulti_mul_ιMulti u v
    rw [hProd]
    change ((Pi.basisFun ℝ (Fin r)).exteriorPower r).coord t
      (exteriorPower.ιMulti ℝ r (Fin.append u v)) = _
    rw [minor_coord, hid]
    congr 1
    ext i j
    simp only [Matrix.of_apply, id_eq, appendColumns]
    refine Fin.addCases ?_ ?_ j
    · intro i'
      simp [u]
    · intro j'
      simp [v]
  have hminorA (I : powersetCard (Fin r) m) :
      (b.exteriorPower m).repr U I = (A.submatrix (ofFinEmbEquiv.symm I) id).det :=
    minor_coord I u
  have hminorB (J : powersetCard (Fin r) n) :
      (b.exteriorPower n).repr W J = (B.submatrix (ofFinEmbEquiv.symm J) id).det :=
    minor_coord J v
  have hVol : V (b.exteriorPower r t) = 1 := by simp [V]
  have hpair (I : powersetCard (Fin r) m) (J : powersetCard (Fin r) n) :
      V (P (b.exteriorPower m I) (b.exteriorPower n J)) =
        if J = powersetCard.compl hcardSwap I then (((Set.powersetCard.sign I) : ℤ) : ℝ) else 0 := by
    by_cases hd : Disjoint I.val J.val
    · have hJ := (powersetCard.disjoint_iff_eq_compl hcardSwap).mp hd.symm
      rw [ite_eq_left hJ]
      have hUnion : I.val ∪ J.val = Finset.univ :=
        Finset.eq_univ_of_card _ (by simp [hd, hcard])
      have hw : P (b.exteriorPower m I) (b.exteriorPower n J) = (Set.powersetCard.sign I) • b.exteriorPower r t := by
        apply Subtype.ext
        rw [exteriorPower.wedge_apply_of_disjoint b hcard hd, hUnion, SetLike.val_smul_of_tower,
          ← ExteriorAlgebra.basis_eq_coe_basis b t]
      rw [hw, map_zsmul_unit, hVol]
      change ((Set.powersetCard.sign I : ℤ) • (1 : ℝ)) = _
      simp [zsmul_eq_mul]
    · have hJ : J ≠ powersetCard.compl hcardSwap I := fun e => hd ((powersetCard.disjoint_iff_eq_compl hcardSwap).2 e).symm
      rw [ite_eq_right hJ, exteriorPower.wedge_apply_of_not_disjoint b hd, map_zero]
  rw [← htop, ← (b.exteriorPower m).sum_repr U, ← (b.exteriorPower n).sum_repr W]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hminorA, hminorB, hpair]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  rw [Finset.sum_eq_single (powersetCard.compl hcardSwap I)]
  · rw [ite_eq_left rfl]
    ring
  · intro J _ hJ
    simp [hJ]
  · simp

end LevyProbe
