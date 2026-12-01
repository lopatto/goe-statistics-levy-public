module

public import Gaussian.GOEGUECountVariance
public import Gaussian.GOEGUEDensityShape
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Exponential

/-! The centered exponential count bound from the Bernoulli eigenvalues
of the unitary Hermite restriction Gram matrix. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set Unitary
open scoped BigOperators

namespace LevyProbe

private theorem centered_bernoulli_exp_le {p t : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (ht : |t| ≤ 1) :
    Real.exp (-(t * p)) * (1 + (Real.exp t - 1) * p) ≤ Real.exp (t ^ 2 * (p * (1 - p))) := by
  have hpm : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have hLeft : |-(t * p)| ≤ 1 := by
    rw [abs_neg, abs_mul, abs_of_nonneg hp₀]
    exact (mul_le_of_le_one_left hp₀ ht).trans hp₁
  have hRight : |t * (1 - p)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hpm]
    exact (mul_le_of_le_one_left hpm ht).trans (by linarith only [hp₀])
  have hExp {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
    have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hx)
    linarith only [h]
  calc
    _ = (1 - p) * Real.exp (-(t * p)) + p * Real.exp (t * (1 - p)) := by
      rw [show t * (1 - p) = -(t * p) + t by ring, Real.exp_add]
      ring
    _ ≤ (1 - p) * (1 + -(t * p) + (-(t * p)) ^ 2) +
        p * (1 + t * (1 - p) + (t * (1 - p)) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (hExp hLeft) hpm)
        (mul_le_mul_of_nonneg_left (hExp hRight) hp₀)
    _ = t ^ 2 * (p * (1 - p)) + 1 := by ring
    _ ≤ _ := Real.add_one_le_exp _

/-- A unitary count centered by the restriction trace has a centered
exponential moment bounded by its variance trace for small real tilts. -/
theorem integral_exp_centered_coordinateCount_gueOscillatorModel_le (n : ℕ) {s : Set ℝ}
    (hs : MeasurableSet s) {t : ℝ} (ht : |t| ≤ 1) :
    let A := hermiteRestrictionGram n s
    (∫ x : Fin n → ℝ, Real.exp (t * ((coordinateCount s x : ℝ) - A.trace)) ∂gueOscillatorModel n) ≤
      Real.exp (t ^ 2 * (A * (1 - A)).trace) := by
  classical
  intro A
  let hA := hermiteRestrictionGram_posSemidef n s
  let p := hA.isHermitian.eigenvalues
  let D := Matrix.diagonal p
  let U := hA.isHermitian.eigenvectorUnitary
  let C := conjStarAlgAut ℝ _ U
  have hU : (star U).val * U.val = (1 : Matrix (Fin n) (Fin n) ℝ) := Unitary.coe_star_mul_self U
  have hAD : A = C D := hA.isHermitian.spectral_theorem
  have hAC : (1 - A).PosSemidef := by
    have h : 1 - A = hermiteRestrictionGram n sᶜ := by
      rw [sub_eq_iff_eq_add, add_comm]
      exact (hermiteRestrictionGram_add_compl n hs).symm
    rw [h]
    exact hermiteRestrictionGram_posSemidef n sᶜ
  have hDA : 1 - A = C (1 - D) := by rw [map_sub, map_one, ← hAD]
  have hDC : 1 - D = Matrix.diagonal (fun i => 1 - p i) := by
    unfold D
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
  have hDPos : (1 - D).PosSemidef := by
    rw [hDA] at hAC
    unfold C at hAC
    rw [conjStarAlgAut_apply, ← Unitary.coe_star] at hAC
    exact (Unitary.isUnit_coe (U := U)).posSemidef_star_right_conjugate_iff.mp hAC
  have hp₀ (i : Fin n) : 0 ≤ p i := hA.eigenvalues_nonneg i
  have hp₁ (i : Fin n) : p i ≤ 1 := by
    rw [hDC, Matrix.posSemidef_diagonal_iff] at hDPos
    exact sub_nonneg.mp (hDPos i)
  have hTrace : A.trace = ∑ i, p i := hA.isHermitian.trace_eq_sum_eigenvalues
  have hVar : (A * (1 - A)).trace = ∑ i, p i * (1 - p i) := by
    have hMat : A * (1 - A) = C (D * (1 - D)) := by rw [map_mul, ← hAD, ← hDA]
    rw [hMat]
    unfold C
    rw [conjStarAlgAut_apply, ← Unitary.coe_star, Matrix.trace_mul_cycle,
      hU, one_mul, hDC, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  let z := Real.exp t
  let d (i : Fin n) := 1 + (z - 1) * p i
  have hDet : (1 + (z - 1) • A).det = ∏ i, d i := by
    have hConj : (1 : Matrix (Fin n) (Fin n) ℝ) + (z - 1) • A =
        C (1 + (z - 1) • D) := by rw [map_add, map_one, map_smul, ← hAD]
    rw [hConj]
    unfold C
    rw [conjStarAlgAut_apply, ← Unitary.coe_star, Matrix.det_mul, Matrix.det_mul]
    have hUD : (star U).val.det * U.val.det = 1 := by
      rw [← Matrix.det_mul, hU, Matrix.det_one]
    calc
      _ = (1 + (z - 1) • D).det * ((star U).val.det * U.val.det) := by ring
      _ = (1 + (z - 1) • D).det := by rw [hUD, mul_one]
      _ = _ := by
        have hDiag : (1 : Matrix (Fin n) (Fin n) ℝ) + (z - 1) • D = Matrix.diagonal d := by
          unfold D
          rw [← Matrix.diagonal_smul, ← Matrix.diagonal_one, ← Matrix.diagonal_add]
          rfl
        rw [hDiag, Matrix.det_diagonal]
  have hIntegrand (x : Fin n → ℝ) : Real.exp (t * ((coordinateCount s x : ℝ) - A.trace)) =
      Real.exp (-(t * A.trace)) * z ^ coordinateCount s x := by
    unfold z
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hExp : Real.exp (-(t * A.trace)) = ∏ i : Fin n, Real.exp (-(t * p i)) := by
    rw [hTrace, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp_rw [hIntegrand]
  rw [integral_const_mul, integral_gueOscillatorModel, integral_pow_coordinateCount_gueOscillatorDensity n z hs,
    hDet, hExp, ← Finset.prod_mul_distrib]
  have hPos (i : Fin n) : 0 ≤ Real.exp (-(t * p i)) * d i := by
    have hd : d i = (1 - p i) + z * p i := by unfold d; ring
    rw [hd]
    have hz : 0 < z := Real.exp_pos _
    exact mul_nonneg (Real.exp_pos _).le
      (add_nonneg (sub_nonneg.mpr (hp₁ i)) (mul_nonneg hz.le (hp₀ i)))
  calc
    _ ≤ ∏ i : Fin n, Real.exp (t ^ 2 * (p i * (1 - p i))) := by
      apply Finset.prod_le_prod₀ (fun i _ => hPos i)
      intro i _
      exact centered_bernoulli_exp_le (hp₀ i) (hp₁ i) ht
    _ = _ := by rw [hVar, Finset.mul_sum, Real.exp_sum]

end LevyProbe
