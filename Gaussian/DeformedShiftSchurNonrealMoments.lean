module

public import Gaussian.DeformedShiftSchurResponseMoments
public import Gaussian.SchurWickBilinearUniformMoments
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-! Gaussian cavity response square integrability in both spectral half-planes. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace LevyProbe

/-- Every nonreal minor resolvent has the inverse absolute height operator bound. -/
theorem opNorm_minorResolvent_le_inv_abs_height {n : ℕ} (w : UpperEntries n)
    (i : Fin n) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    ‖minorResolvent w i E η‖ ≤ |η|⁻¹ := by
  let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
  let e : {a : Fin n // a ≠ i} → Fin n := Subtype.val
  have hz : z.im = η := by simp [z,Complex.mul_im]
  have h := ((complexifiedMatrix_isHermitian w).submatrix e).l2_opNorm_inv_sub_smul_one_le
    (show RCLike.im z ≠ 0 by change z.im ≠ 0; rw [hz]; exact hη)
  change ‖minorResolvent w i E η‖ ≤ |z.im|⁻¹ at h
  simpa only [hz] using h

/-- The exact denominator row fluctuation is square integrable at any nonreal height. -/
theorem memLp_gaussianSchurFluctuation_empty_of_ne
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    MemLp (fun w => gaussianSchurFluctuation w t i ∅ E η) 2 (gaussianFrom u t) := by
  let A (w : UpperEntries n) := minorResolvent w i E η
  have hA j k : Measurable (fun w => A w j k) := measurable_minorResolvent_apply i j k E hη
  have hBound w j k : ‖A w j k‖ ≤ |η|⁻¹ :=
    (Matrix.norm_apply_le_l2_opNorm (A w) j k).trans (opNorm_minorResolvent_le_inv_abs_height w i E hη)
  have h := memLp_gaussianMinorRowCentered_of_entry_bound u hu i ht A hA hBound
  simpa only [A,minorResolvent_zeroSites_singleton,gaussianSchurFluctuation,
    excludedSchurCoefficient_empty _ _ _ _ hη] using h

/-- The exact deletion response centered at the minor-square trace is
square integrable in both half-planes. -/
theorem memLp_deformedShiftSchurTraceResponseCentered_of_ne
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    MemLp (fun w => deformedShiftSchurTraceResponseCentered w i t E η) 2 (gaussianFrom u t) := by
  let J := {j : Fin n // j ≠ i}
  let G (w : UpperEntries n) := minorResolvent w i E η
  let A (w : UpperEntries n) := G w*G w
  have hA (j k : J) : Measurable (fun w => A w j k) := by
    simp only [A,Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun l _ =>
      (measurable_minorResolvent_apply i j l E hη).mul (measurable_minorResolvent_apply i l k E hη)
  have hBound (w : UpperEntries n) (j k : J) : ‖A w j k‖ ≤ (|η|⁻¹)^2 := by
    refine (Matrix.norm_apply_le_l2_opNorm (A w) j k).trans ((norm_mul_le (G w) (G w)).trans ?_)
    rw [pow_two]
    exact mul_le_mul (opNorm_minorResolvent_le_inv_abs_height w i E hη)
      (opNorm_minorResolvent_le_inv_abs_height w i E hη) (norm_nonneg _) (by positivity)
  have hRow (w : UpperEntries n) : (fun j : J => symmetricFill w i j) = fun j : J => symmetricFill w j i := by
    funext j
    simp only [symmetricFill,min_comm,max_comm]
  have h : MemLp (fun w => realRowQuadraticForm (A (zeroSites w {i})) (fun j => symmetricFill w i j)-
      ((t/(n : ℝ) : ℝ) : ℂ)*(A (zeroSites w {i})).trace) 2 (gaussianFrom u t) :=
    memLp_gaussianMinorRowCentered_of_entry_bound u hu i ht A hA hBound
  have hEq : (fun w => realRowQuadraticForm (A (zeroSites w {i})) (fun j => symmetricFill w i j)-
        ((t/(n : ℝ) : ℝ) : ℂ)*(A (zeroSites w {i})).trace) =
      fun w => deformedShiftSchurTraceResponseCentered w i t E η := by
    funext w
    simp only [A,G,minorResolvent_zeroSites_singleton,deformedShiftSchurTraceResponseCentered,
      deformedShiftSchurTraceResponse_eq_realRowQuadraticForm_of_ne _ i E hη]
    rw [hRow w]
  rwa [hEq] at h

end LevyProbe
