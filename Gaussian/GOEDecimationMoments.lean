module

public import Gaussian.GOEDecimationGaussian
public import Gaussian.GOEAndreief
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block

/-! Integrating the interlacing odd ranks of the Gaussian orthogonal superposition. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Polynomial Set
open scoped BigOperators

namespace LevyProbe

/-- The prefix interval cut off by the next even rank. The last prefix is the full line. -/
def decimationPrefix {n : ℕ} (y : Fin n → ℝ) (i : Fin (n + 1)) : Set ℝ :=
  if hi : i.val < n then Iic (y ⟨i.val, hi⟩) else univ

/-- The preceding cut index, with zero mapped to itself. -/
def cutPredecessor {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- The preceding prefix, with an empty prefix before the first cut. -/
def decimationPreviousPrefix {n : ℕ} (y : Fin n → ℝ) (i : Fin (n + 1)) : Set ℝ :=
  if i.val = 0 then ∅ else decimationPrefix y (cutPredecessor i)

/-- The allowed interval for an odd rank between its two neighboring even ranks. -/
def decimationInterval {n : ℕ} (y : Fin n → ℝ) (i : Fin (n + 1)) : Set ℝ :=
  decimationPrefix y i \ decimationPreviousPrefix y i

private theorem measurableSet_decimationPrefix {n : ℕ} (y : Fin n → ℝ) (i : Fin (n + 1)) :
    MeasurableSet (decimationPrefix y i) := by
  unfold decimationPrefix
  split_ifs <;> simp

private theorem measurableSet_decimationPreviousPrefix {n : ℕ} (y : Fin n → ℝ) (i : Fin (n + 1)) :
    MeasurableSet (decimationPreviousPrefix y i) := by
  unfold decimationPreviousPrefix
  split_ifs
  · exact MeasurableSet.empty
  · exact measurableSet_decimationPrefix _ _

/-- Each individual odd-rank restriction is measurable. -/
theorem measurableSet_decimationInterval {n : ℕ} (y : Fin n → ℝ) (i : Fin (n + 1)) :
    MeasurableSet (decimationInterval y i) :=
  MeasurableSet.diff (measurableSet_decimationPrefix y i) (measurableSet_decimationPreviousPrefix y i)

private theorem decimationPrefix_monotone {n : ℕ} {y : Fin n → ℝ} (hy : Monotone y) :
    Monotone (decimationPrefix y) := by
  intro i j hij
  have hij' : i.val ≤ j.val := hij
  by_cases hj : j.val < n
  · simp only [decimationPrefix, dite_eq_left hj, dite_eq_left (hij'.trans_lt hj)]
    exact Iic_subset_Iic.mpr (hy hij')
  · simp only [decimationPrefix, dite_eq_right hj]
    exact subset_univ _

private theorem decimationPreviousPrefix_subset {n : ℕ} {y : Fin n → ℝ} (hy : Monotone y) (i : Fin (n + 1)) :
    decimationPreviousPrefix y i ⊆ decimationPrefix y i := by
  by_cases hi : i.val = 0
  · simp [decimationPreviousPrefix, hi]
  · rw [decimationPreviousPrefix, ite_eq_right hi]
    exact decimationPrefix_monotone hy (show (cutPredecessor i).val ≤ i.val from Nat.sub_le _ _)

private def decimationPrefixMoment {n : ℕ} (y : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => ∫ x in decimationPrefix y i, decimationHermiteGaussian j x

private def decimationIntervalMoment {n : ℕ} (y : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => ∫ x in decimationInterval y i, decimationHermiteGaussian j x

private def previousRowMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => if j.val + 1 = i.val then 1 else 0

private theorem previousRowMatrix_mul {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin (n + 1)) : (previousRowMatrix n * A) i j =
      if i.val = 0 then 0 else A (cutPredecessor i) j := by
  rw [Matrix.mul_apply]
  simp only [previousRowMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  by_cases hi : i.val = 0
  · simp [hi]
  · rw [ite_eq_right hi, Finset.sum_eq_single (cutPredecessor i)]
    · have hv : (cutPredecessor i).val + 1 = i.val := by
        change i.val - 1 + 1 = i.val
        omega
      rw [ite_eq_left hv]
    · intro k _ hk
      have hn : k.val + 1 ≠ i.val := fun he => hk (Fin.ext (by change k.val = i.val - 1; omega))
      rw [ite_eq_right hn]
    · simp

private theorem det_decimationIntervalMoment_eq_prefix {n : ℕ} {y : Fin n → ℝ} (hy : Monotone y) :
    (decimationIntervalMoment y).det = (decimationPrefixMoment y).det := by
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := 1 - previousRowMatrix n
  have hL : L.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hval : i.val < j.val := hij
    have hn : j.val + 1 ≠ i.val := by omega
    simp [L, previousRowMatrix, ne_of_lt hij, hn]
  have hDetL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    simp [L, previousRowMatrix]
  have hEq : decimationIntervalMoment y = L * decimationPrefixMoment y := by
    ext i j
    change (∫ x in decimationInterval y i, decimationHermiteGaussian j x) = _
    change _ = ((1 - previousRowMatrix n) * decimationPrefixMoment y) i j
    rw [sub_mul, one_mul, Matrix.sub_apply, previousRowMatrix_mul]
    have h := integral_inter_add_sdiff (f := decimationHermiteGaussian j.val)
      (s := decimationPrefix y i) (measurableSet_decimationPreviousPrefix y i)
      (integrable_decimationHermiteGaussian j.val).integrableOn
    rw [inter_eq_right.mpr (decimationPreviousPrefix_subset hy i)] at h
    change _ = (∫ x in decimationPrefix y i, decimationHermiteGaussian j x) -
      if i.val = 0 then 0 else ∫ x in decimationPrefix y (cutPredecessor i), decimationHermiteGaussian j x
    have hPrev : (∫ x in decimationPreviousPrefix y i, decimationHermiteGaussian j x) =
        if i.val = 0 then 0 else ∫ x in decimationPrefix y (cutPredecessor i), decimationHermiteGaussian j x := by
      by_cases hi : i.val = 0 <;> simp [decimationPreviousPrefix, hi]
    rw [← hPrev]
    unfold decimationInterval
    linarith only [h]
  rw [hEq, Matrix.det_mul, hDetL, one_mul]

/-- Monic Hermite polynomials preserve the Vandermonde evaluation determinant. -/
theorem det_hermiteEval_scaled {n : ℕ} (a w : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n => w i * aeval (a i) (hermite j.val)).det =
      (∏ i, w i) * (Matrix.vandermonde a).det := by
  let p (j : Fin n) := (hermite j.val).map (Int.castRingHom ℝ)
  have hmonic (j : Fin n) : (p j).Monic := (hermite_monic j.val).map _
  have hdeg (j : Fin n) : (p j).natDegree = j.val := by
    rw [(hermite_monic j.val).natDegree_map _, natDegree_hermite]
  have heval : (Matrix.of fun i j : Fin n => aeval (a i) (hermite j.val)) =
      Matrix.of (fun i j : Fin n => (p j).eval (a i)) := by
    ext i j
    simp [p, Polynomial.eval_map, Polynomial.aeval_def]
  calc
    _ = (∏ i, w i) * (Matrix.of fun i j : Fin n => aeval (a i) (hermite j.val)).det :=
      Matrix.det_mul_column w _
    _ = _ := by rw [heval, ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ _ hdeg hmonic]

private theorem det_decimationPrefixMoment {n : ℕ} (y : Fin n → ℝ) :
    (decimationPrefixMoment y).det = Real.sqrt (2 * Real.pi) *
      (∏ i, decimationGaussian (y i)) * (Matrix.vandermonde y).det := by
  let P := decimationPrefixMoment y
  have hzero : P (Fin.last n) 0 = Real.sqrt (2 * Real.pi) := by
    simp [P, decimationPrefixMoment, decimationPrefix, integral_decimationHermiteGaussian_zero]
  have hsucc (j : Fin n) : P (Fin.last n) j.succ = 0 := by
    simp [P, decimationPrefixMoment, decimationPrefix, integral_decimationHermiteGaussian_succ]
  have hminor : P.submatrix Fin.castSucc Fin.succ = Matrix.of (fun i j : Fin n =>
      (-decimationGaussian (y i)) * aeval (y i) (hermite j.val)) := by
    ext i j
    have hcut : decimationPrefix y i.castSucc = Iic (y i) := by
      simp [decimationPrefix, i.isLt]
    change (∫ z in decimationPrefix y i.castSucc, decimationHermiteGaussian (j.val + 1) z) = _
    rw [hcut, integral_decimationHermiteGaussian_Iic_succ]
    simp only [decimationHermiteGaussian, Matrix.of_apply]
    ring
  change P.det = _
  rw [Matrix.det_succ_row P (Fin.last n), Fin.sum_univ_succ]
  simp only [hzero, hsucc, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_last, Fin.val_zero,
    Fin.succAbove_last, Fin.succAbove_zero, hminor, det_hermiteEval_scaled, Finset.prod_neg, Finset.card_univ,
    Fintype.card_fin]
  have hs : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = (((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n)) * (Real.sqrt (2 * Real.pi) *
        (∏ i, decimationGaussian (y i)) * (Matrix.vandermonde y).det) := by ring
    _ = _ := by rw [hs, one_mul]

private theorem det_evaluationMatrix_decimationGaussian {n : ℕ} (a : Fin n → ℝ) :
    (evaluationMatrix (fun i : Fin n => decimationHermiteGaussian i) a).det =
      (∏ i, decimationGaussian (a i)) * (Matrix.vandermonde a).det := by
  have hm : (evaluationMatrix (fun i : Fin n => decimationHermiteGaussian i) a).transpose =
      Matrix.of (fun i j : Fin n => decimationGaussian (a i) * aeval (a i) (hermite j.val)) := by
    ext i j
    simp [evaluationMatrix, decimationHermiteGaussian, mul_comm]
  rw [← det_transpose (evaluationMatrix (fun i : Fin n => decimationHermiteGaussian i) a), hm, det_hermiteEval_scaled]

/-- The Gaussian-weighted Vandermonde is integrable over any box with Lebesgue coordinate measures. -/
theorem integrable_vandermondeGaussian_pi_restrict {n : ℕ} (s : Fin n → Set ℝ) :
    Integrable (fun a : Fin n → ℝ => (∏ i, decimationGaussian (a i)) * (Matrix.vandermonde a).det)
      (Measure.pi fun i => (volume : Measure ℝ).restrict (s i)) := by
  simp_rw [← det_evaluationMatrix_decimationGaussian]
  exact integrable_det_evaluationMatrix_pi (fun i : Fin n => decimationHermiteGaussian i)
    (fun i _ => (integrable_decimationHermiteGaussian i).integrableOn)

/-- The interlacing odd-coordinate Gaussian Vandermonde integral is exactly a Gaussian
weight times the Vandermonde of the fixed even coordinates. -/
theorem integral_decimationIntervals_vandermonde {n : ℕ} {y : Fin n → ℝ} (hy : Monotone y) :
    (∫ a : Fin (n + 1) → ℝ, (∏ i, decimationGaussian (a i)) * (Matrix.vandermonde a).det
      ∂(Measure.pi fun i => (volume : Measure ℝ).restrict (decimationInterval y i))) =
      Real.sqrt (2 * Real.pi) * (∏ i, decimationGaussian (y i)) * (Matrix.vandermonde y).det := by
  let f (i : Fin (n + 1)) := decimationHermiteGaussian i.val
  have hF (i j : Fin (n + 1)) : Integrable (f i) (volume.restrict (decimationInterval y j)) :=
    (integrable_decimationHermiteGaussian i.val).integrableOn
  have hd : (fun a : Fin (n + 1) → ℝ => (∏ i, decimationGaussian (a i)) * (Matrix.vandermonde a).det) =
      fun a => (evaluationMatrix f a).det := funext fun a => (det_evaluationMatrix_decimationGaussian a).symm
  rw [hd, integral_det_evaluationMatrix_pi f hF]
  change (decimationIntervalMoment y).transpose.det = _
  rw [det_transpose, det_decimationIntervalMoment_eq_prefix hy, det_decimationPrefixMoment]

end LevyProbe
