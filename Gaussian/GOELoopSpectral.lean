module

public import Gaussian.GOELoopNormalized
public import Gaussian.ShiftHelfferTrace

/-! Products of spectral multipliers in the normalized GOE loop equation. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace LevyProbe

private def spectralFrame {n : ℕ} (w : UpperEntries n) : Matrix (Fin n) (Fin n) ℂ :=
  Complex.ofRealHom.mapMatrix
    ((symmetricFill_isHermitian w).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

private def spectralFrameInverse {n : ℕ} (w : UpperEntries n) : Matrix (Fin n) (Fin n) ℂ :=
  Complex.ofRealHom.mapMatrix
    (star ((symmetricFill_isHermitian w).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))

private theorem spectralFrameInverse_mul {n : ℕ} (w : UpperEntries n) :
    spectralFrameInverse w * spectralFrame w = 1 := by
  simpa only [spectralFrame, spectralFrameInverse, map_mul, map_one, Unitary.coe_star] using
    congrArg Complex.ofRealHom.mapMatrix
      (Unitary.coe_star_mul_self (symmetricFill_isHermitian w).eigenvectorUnitary)

/-- The finite spectral multiplier in the eigenbasis of the real symmetric matrix. -/
def realSymmetricSpectralMultiplier {n : ℕ} (w : UpperEntries n) (d : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Complex.ofRealHom.mapMatrix
      ((symmetricFill_isHermitian w).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
    Matrix.diagonal d * Complex.ofRealHom.mapMatrix
      (star ((symmetricFill_isHermitian w).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))

theorem realSymmetricSpectralMultiplier_apply {n : ℕ} (w : UpperEntries n)
    (d : Fin n → ℂ) (i j : Fin n) :
    realSymmetricSpectralMultiplier w d i j =
      ∑ k, (((symmetricFill_isHermitian w).eigenvectorBasis k i *
        (symmetricFill_isHermitian w).eigenvectorBasis k j : ℝ) : ℂ) * d k := by
  have hU (i k : Fin n) : spectralFrame w i k =
      ((symmetricFill_isHermitian w).eigenvectorBasis k i : ℂ) := by
    simp [spectralFrame, RingHom.mapMatrix_apply]
  have hV (i k : Fin n) : spectralFrameInverse w k i =
      ((symmetricFill_isHermitian w).eigenvectorBasis k i : ℂ) := by
    simp [spectralFrameInverse, RingHom.mapMatrix_apply, Matrix.star_apply]
  change (spectralFrame w * Matrix.diagonal d * spectralFrameInverse w) i j = _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, hU, hV, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem realSymmetricSpectralMultiplier_symmetric {n : ℕ} (w : UpperEntries n)
    (d : Fin n → ℂ) (i j : Fin n) :
    realSymmetricSpectralMultiplier w d i j = realSymmetricSpectralMultiplier w d j i := by
  simp_rw [realSymmetricSpectralMultiplier_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm
    ((symmetricFill_isHermitian w).eigenvectorBasis k i)
    ((symmetricFill_isHermitian w).eigenvectorBasis k j)]

theorem realSymmetricSpectralMultiplier_mul {n : ℕ} (w : UpperEntries n)
    (d c : Fin n → ℂ) :
    realSymmetricSpectralMultiplier w d * realSymmetricSpectralMultiplier w c =
      realSymmetricSpectralMultiplier w (fun i => d i * c i) := by
  change (spectralFrame w * Matrix.diagonal d * spectralFrameInverse w) *
    (spectralFrame w * Matrix.diagonal c * spectralFrameInverse w) =
    spectralFrame w * Matrix.diagonal (fun i => d i * c i) * spectralFrameInverse w
  calc
    _ = spectralFrame w * (Matrix.diagonal d * (spectralFrameInverse w * spectralFrame w) *
        Matrix.diagonal c) * spectralFrameInverse w := by simp only [mul_assoc]
    _ = _ := by rw [spectralFrameInverse_mul, mul_one, Matrix.diagonal_mul_diagonal]

theorem trace_realSymmetricSpectralMultiplier {n : ℕ} (w : UpperEntries n)
    (d : Fin n → ℂ) :
    Matrix.trace (realSymmetricSpectralMultiplier w d) = ∑ i, d i := by
  change Matrix.trace (spectralFrame w * Matrix.diagonal d * spectralFrameInverse w) = _
  rw [Matrix.trace_mul_comm, ← mul_assoc, spectralFrameInverse_mul, one_mul, Matrix.trace_diagonal]

theorem resolventMatrix_eq_realSymmetricSpectralMultiplier {n : ℕ} (w : UpperEntries n)
    (E η : ℝ) :
    resolventMatrix w E η =
      realSymmetricSpectralMultiplier w (fun i => helfferScalarResolvent (eigenvalue w i) E η) := by
  ext i j
  rw [realSymmetricSpectralMultiplier_apply]
  change resolventEntry w i j E η = _
  simp only [resolventEntry, helfferScalarResolvent, div_eq_mul_inv]

/-- The derivative correction in the GOE loop is the average of squared poles. -/
theorem normalizedResolventSquareTrace_eq_sum {n : ℕ} (w : UpperEntries n) (E η : ℝ) :
    normalizedResolventSquareTrace w E η =
      (∑ i, helfferScalarResolvent (eigenvalue w i) E η ^ 2) / (n : ℂ) := by
  simp only [normalizedResolventSquareTrace, resolventMatrix_eq_realSymmetricSpectralMultiplier,
    realSymmetricSpectralMultiplier_mul, trace_realSymmetricSpectralMultiplier, pow_two]

/-- The doubled-variance diagonal and the doubled off-diagonal directional
derivative combine into a single spectral weighted response. -/
theorem goeResolventLoopResponse_eq_spectral {n : ℕ}
    (D : UpperIndex n → UpperEntries n → ℂ) (w : UpperEntries n) (E η : ℝ)
    (d : Fin n → ℂ) (β : ℂ)
    (hD : ∀ k : UpperIndex n, D k w = (if k.val.1 = k.val.2 then 1 else 2) *
      β * realSymmetricSpectralMultiplier w d k.val.1 k.val.2) :
    goeResolventLoopResponse D w E η =
      (2 * β) * ∑ i, d i * helfferScalarResolvent (eigenvalue w i) E η := by
  let G := resolventMatrix w E η
  let A := realSymmetricSpectralMultiplier w d
  have hPair (i j : Fin n) : (upperSiteOfPair i j).val.1 = (upperSiteOfPair i j).val.2 ↔ i = j := by
    rcases le_total i j with h | h
    · simp [upperSiteOfPair, min_eq_left h, max_eq_right h]
    · simp [upperSiteOfPair, min_eq_right h, max_eq_left h, eq_comm]
  have hA (i j : Fin n) : A (upperSiteOfPair i j).val.1 (upperSiteOfPair i j).val.2 = A i j := by
    rcases le_total i j with h | h
    · simp [upperSiteOfPair, min_eq_left h, max_eq_right h]
    · simpa only [upperSiteOfPair, min_eq_right h, max_eq_left h] using
        realSymmetricSpectralMultiplier_symmetric w d j i
  calc
    _ = ∑ i, ∑ j, (2 * β) * (A i j * G j i) := by
      unfold goeResolventLoopResponse
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hD (upperSiteOfPair i j)]
      change (if i = j then 2 else 1) * G j i *
        ((if (upperSiteOfPair i j).val.1 = (upperSiteOfPair i j).val.2 then 1 else 2) *
          β * A (upperSiteOfPair i j).val.1 (upperSiteOfPair i j).val.2) = _
      simp only [hPair, hA]
      by_cases hij : i = j <;> simp only [hij, if_true, if_false] <;> ring
    _ = (2 * β) * Matrix.trace (A * G) := by
      change _ = (2 * β) * ∑ i, ∑ j, A i j * G j i
      simp only [Finset.mul_sum]
    _ = _ := by
      dsimp only [A, G]
      rw [resolventMatrix_eq_realSymmetricSpectralMultiplier,
        realSymmetricSpectralMultiplier_mul, trace_realSymmetricSpectralMultiplier]

end LevyProbe
