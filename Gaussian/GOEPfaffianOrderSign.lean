module

public import Gaussian.GOEAtomPartitionSign

/-! Determinant and sign Pfaffian change sign together when ordering the
arguments, also for an oscillator line with an added largest point. -/

@[expose] public section

noncomputable section

open Equiv Matrix
open scoped Matrix

namespace LevyProbe

/-- Sign kernel for any linear order, with the real GOE normalization. -/
def goeOrderSign {X : Type*} [LinearOrder X] (x y : X) : ℝ :=
  if y < x then 1 / 2 else if x < y then -(1 / 2) else 0

theorem goeOrderSign_swap {X : Type*} [LinearOrder X] (x y : X) :
    goeOrderSign y x = -goeOrderSign x y := by
  rcases lt_trichotomy x y with h | rfl | h
  · simp [goeOrderSign, h, h.asymm]
  · simp [goeOrderSign]
  · simp [goeOrderSign, h, h.asymm]

theorem abs_goeOrderSign_le_half {X : Type*} [LinearOrder X] (x y : X) :
    |goeOrderSign x y| ≤ 1 / 2 := by
  unfold goeOrderSign
  split_ifs <;> norm_num

/-- A determinant with constant sign on increasing tuples can be recovered
from the sign Pfaffian times its absolute value on the full tuple space. -/
theorem det_mul_goePfaffian_orderSign {X : Type*} [LinearOrder X] (m : ℕ)
    (f : GOEPairedIndex m → X → ℝ) (s : ℝ)
    (hSign : ∀ y : GOEPairedIndex m → X, StrictMono (y ∘ (goePairedHermiteOrder m).symm) →
      (evaluationMatrix f y).det = s * |(evaluationMatrix f y).det|)
    (x : GOEPairedIndex m → X) :
    (evaluationMatrix f x).det *
      goePfaffian (Matrix.of fun i j => goeOrderSign (x i) (x j)) =
        (s * goePfaffian (goeCanonicalSign m)) * |(evaluationMatrix f x).det| := by
  classical
  by_cases hx : Function.Injective x
  · let e := goePairedHermiteOrder m
    let v := x ∘ e.symm
    let τ := _root_.Tuple.sort v
    let σ : Perm (GOEPairedIndex m) := e.trans (τ.trans e.symm)
    let y := x ∘ σ
    have hSort : StrictMono (y ∘ e.symm) := by
      have h := (_root_.Tuple.monotone_sort v).strictMono_of_injective ((hx.comp e.symm.injective).comp τ.injective)
      have hVY : y ∘ e.symm = v ∘ τ := by
        funext i
        simp [y, σ, v]
      rwa [hVY]
    let M := evaluationMatrix f x
    let N : Matrix (GOEPairedIndex m) (GOEPairedIndex m) ℝ := Matrix.of fun i j => goeOrderSign (x i) (x j)
    let c : ℝ := ((σ.sign : ℤ) : ℝ)
    have hY : evaluationMatrix f y = M.submatrix id σ := rfl
    have hN : (Matrix.of fun i j => goeOrderSign (y i) (y j)) = N.submatrix σ σ := rfl
    have hc : c * c = 1 := by
      have h : (σ.sign : ℤ) * (σ.sign : ℤ) = 1 := by
        simpa only [Units.val_mul, Units.val_one] using congrArg (fun w : ℤˣ => (w : ℤ)) (Int.units_mul_self σ.sign)
      dsimp [c]
      exact_mod_cast h
    have hD : (evaluationMatrix f y).det = c * M.det := by rw [hY, Matrix.det_permute']
    have hP : goePfaffian (Matrix.of fun i j => goeOrderSign (y i) (y j)) = c * goePfaffian N := by
      rw [hN]
      exact goePfaffian_submatrix_perm N σ
    have habs : |(evaluationMatrix f y).det| = |M.det| := by
      rw [hY]
      exact Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) σ _
    have hs : (Matrix.of fun i j => goeOrderSign (y i) (y j)) = goeCanonicalSign m := by
      ext i j
      have hEq (r : GOEPairedIndex m) : y r = (y ∘ e.symm) (e r) := by simp
      change goeOrderSign (y i) (y j) = goeKernelSign ((e i).val : ℝ) ((e j).val : ℝ)
      rw [hEq i, hEq j]
      simp only [goeOrderSign, goeKernelSign, hSort.lt_iff_lt, Nat.cast_lt]
      rfl
    change M.det * goePfaffian N = _
    calc
      _ = (c * M.det) * (c * goePfaffian N) := by
        calc _ = (c * c) * (M.det * goePfaffian N) := by rw [hc, one_mul]
          _ = _ := by ring
      _ = _ := by rw [← hD, ← hP, hs, hSign y hSort, habs]; ring
  · rw [det_evaluationMatrix_eq_zero_of_not_injective _ _ hx, zero_mul, abs_zero, mul_zero]

end LevyProbe
