module

public import Gaussian.IsotropicBasisTransport
public import Gaussian.DiagonalCharacteristic
public import Gaussian.QuadraticTraceConcentration

/-! Exact identity for the directional comparison in the diagonal deformation basis. -/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace LevyProbe

/-- The Gaussian quadratic notation is the literal directional resolvent. -/
theorem directionalResolvent_eq_realRowQuadraticForm {n : ℕ} (y : UpperEntries n)
    (E η : ℝ) (q : Fin n → ℝ) :
    directionalResolvent y E η q =
      realRowQuadraticForm (Matrix.of (fun i j => resolventEntry y i j E η)) q := by
  simp only [directionalResolvent,realRowQuadraticForm,Matrix.mulVec,dotProduct,Finset.mul_sum,Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- At positive height the directional comparison for a diagonal start uses
the literal site weights, with no dependence on the eigenbasis enumeration. -/
theorem comparisonQuadraticForm_diagonal_eq_inversePole {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s E η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (q : Fin n → ℝ) :
    let d := fun i => symmetricFill u i i
    let w := subordinatePoint u s E η
    comparisonQuadraticForm u s E η q = ∑ i, ((q i^2 : ℝ) : ℂ)*inversePole d w i := by
  intro d w
  have hw := (stieltjesVector_diagonal_subordinatePoint hn u hDiag (E := E) hs hη).1
  rw [comparisonQuadraticForm_eq_directionalCharacteristic]
  unfold directionalResolvent
  simp_rw [resolventEntry_eq_diag_inversePole u hDiag hw]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hEq (j : Fin n) :
      (q i : ℂ)*(if i = j then inversePole d w i else 0)*(q j : ℂ) =
        if i = j then ((q i^2 : ℝ) : ℂ)*inversePole d w i else 0 := by
    by_cases h : i = j
    · subst j
      simp only [ite_true,Complex.ofReal_pow]
      ring
    · simp only [ite_eq_right h,mul_zero,zero_mul]
  change (∑ j, (q i : ℂ)*(if i = j then inversePole d w i else 0)*(q j : ℂ)) = _
  simp_rw [hEq]
  simp

end LevyProbe
