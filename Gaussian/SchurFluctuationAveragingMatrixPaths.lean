module

public import Gaussian.SchurFluctuationAveragingPathCancellation
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Prod

/-! Matrix power paths vanish under a deletion difference of higher order. -/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace LevyProbe

private def matrixPathWeight {J : Type*} (A : Matrix J J ℂ) (a b : J → ℂ)
    {k : ℕ} (p : Fin (k+1) → J) : ℂ :=
  a (p 0) * (∏ i : Fin k, A (p i.castSucc) (p i.succ)) * b (p (Fin.last k))

private theorem sum_matrixPathWeight {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℂ) (a b : J → ℂ) (k : ℕ) :
    (∑ p : Fin (k+1) → J, matrixPathWeight A a b p) =
      ∑ j, a j*((A^k)*ᵥb) j := by
  induction k generalizing a with
  | zero =>
    rw [← (Fin.consEquiv (fun _ : Fin 1 => J)).sum_comp (matrixPathWeight A a b),
      Fintype.sum_prod_type,pow_zero,Matrix.one_mulVec]
    simp [matrixPathWeight,Fin.last_zero]
  | succ k ih =>
    have hCons (x : J) (p : Fin (k+1) → J) :
        matrixPathWeight A a b (Fin.cons x p) = a x*matrixPathWeight A (A x) b p := by
      unfold matrixPathWeight
      rw [Fin.prod_univ_succ]
      simp [← Fin.succ_last,mul_assoc]
    rw [← (Fin.consEquiv (fun _ : Fin (k+2) => J)).sum_comp (matrixPathWeight A a b),
      Fintype.sum_prod_type,pow_succ',← Matrix.mulVec_mulVec]
    simp_rw [Fin.consEquiv_apply,hCons,← Finset.mul_sum,ih]
    rfl

/-- Compress both ends of each matrix factor to the same mask. Every
polynomial term below the order of the deletion difference cancels. -/
theorem sum_powerset_sign_mul_masked_matrix_power_eq_zero {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (k : ℕ) (hk : k+1 < T.card)
    (A : Matrix T T ℂ) (a b : T → ℂ) :
    let A' (U : Finset ι) := Matrix.of fun j l : T => if j.val ∈ U ∧ l.val ∈ U then A j l else 0
    let a' (U : Finset ι) (j : T) := if j.val ∈ U then a j else 0
    let b' (U : Finset ι) (j : T) := if j.val ∈ U then b j else 0
    (∑ U ∈ T.powerset, (-1 : ℂ)^U.card *
      ∑ j : T, a' U j*((A' U)^k *ᵥ b' U) j) = 0 := by
  classical
  intro A' a' b'
  have hMask (U : Finset ι) (p : Fin (k+1) → T) :
      matrixPathWeight (A' U) (a' U) (b' U) p =
        if ∀ j, (p j).val ∈ U then matrixPathWeight A a b p else 0 := by
    by_cases h : ∀ j, (p j).val ∈ U
    · simp [matrixPathWeight,A',a',b',h]
    rw [ite_eq_right h]
    obtain ⟨j,hj⟩ := not_forall.mp h
    refine Fin.cases ?_ (fun l hl => ?_) j hj
    · intro h₀
      simp [matrixPathWeight,a',h₀]
    · have hz : (∏ m : Fin k, A' U (p m.castSucc) (p m.succ)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ l)
        simp [A',hl]
      simp [matrixPathWeight,hz]
  simp_rw [← sum_matrixPathWeight,hMask]
  exact sum_powerset_sign_mul_sum_short_paths_eq_zero T (k+1) hk (matrixPathWeight A a b)

end LevyProbe
