module

public import Reduction.Eigenvectors
import Mathlib.Analysis.Complex.Norm

/-!
# Deterministic resolvent bounds at a lower spectral height

Compare two heights at the same energy in the spectral expansion. The two
absolute eigenvector products are bounded by the average of their squares,
so only the imaginary parts of the diagonal at the larger height are needed.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

private def pole (a E η : ℝ) : ℂ := (a : ℂ) - (E : ℂ) - (η : ℂ) * Complex.I

private theorem pole_im (x E η : ℝ) : (pole x E η).im = -η := by
  simp [pole, Complex.sub_im, Complex.mul_im]

private theorem pole_ne_zero (x E : ℝ) {η : ℝ} (hη : 0 < η) : pole x E η ≠ 0 := by
  intro hp
  have him : (pole x E η).im = 0 := by rw [hp, Complex.zero_im]
  rw [pole_im] at him
  linarith

private theorem pole_normSq (x E η : ℝ) : Complex.normSq (pole x E η) = (x - E) ^ 2 + η ^ 2 := by
  rw [Complex.normSq_apply, pole_im]
  simp [pole, Complex.sub_re, Complex.mul_re, pow_two]

private theorem norm_pole_height_ratio (x E : ℝ) {η η₀ : ℝ} (hη : 0 < η) (hη₀ : η ≤ η₀) :
    η * ‖pole x E η₀‖ ≤ η₀ * ‖pole x E η‖ := by
  have hη₀' := hη.trans_le hη₀
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  rw [mul_pow, mul_pow, Complex.sq_norm, Complex.sq_norm, pole_normSq, pole_normSq]
  have hpow : η ^ 2 ≤ η₀ ^ 2 := pow_le_pow_left₀ hη.le hη₀ 2
  calc
    _ = η ^ 2 * (x - E) ^ 2 + η ^ 2 * η₀ ^ 2 := by ring
    _ ≤ η₀ ^ 2 * (x - E) ^ 2 + η ^ 2 * η₀ ^ 2 := by gcongr
    _ = _ := by ring

private theorem norm_pole_inv_diff (x E : ℝ) {η η₀ : ℝ} (hη : 0 < η) (hη₀ : η ≤ η₀) :
    ‖(pole x E η)⁻¹ - (pole x E η₀)⁻¹‖ ≤
      (η₀ / η - 1) * (η₀ / Complex.normSq (pole x E η₀)) := by
  have hη₀' := hη.trans_le hη₀
  let d := pole x E η
  let D := pole x E η₀
  have hd : d ≠ 0 := pole_ne_zero x E hη
  have hD : D ≠ 0 := pole_ne_zero x E hη₀'
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hDn : 0 < ‖D‖ := norm_pos_iff.mpr hD
  have hdiff : D - d = ((η - η₀ : ℝ) : ℂ) * Complex.I := by
    simp only [d, D, pole, Complex.ofReal_sub]
    ring
  have hInv : d⁻¹ - D⁻¹ = (D - d) / (d * D) := by field_simp
  have hratio : ‖d‖⁻¹ ≤ (η₀ / η) * ‖D‖⁻¹ := by
    rw [← one_div ‖d‖, ← one_div ‖D‖, mul_one_div,
      div_le_div_iff₀ hdn hDn, one_mul, div_mul_eq_mul_div, le_div_iff₀ hη]
    simpa only [d, D, mul_comm ‖pole x E η₀‖ η] using norm_pole_height_ratio x E hη hη₀
  change ‖d⁻¹ - D⁻¹‖ ≤ (η₀ / η - 1) * (η₀ / Complex.normSq D)
  rw [hInv, hdiff, norm_div, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hη₀), neg_sub, norm_mul, ← Complex.sq_norm]
  have hfactor : 0 ≤ (η₀ - η) * ‖D‖⁻¹ := mul_nonneg (sub_nonneg.mpr hη₀) (by positivity)
  calc
    _ = ((η₀ - η) * ‖D‖⁻¹) * ‖d‖⁻¹ := by field_simp
    _ ≤ ((η₀ - η) * ‖D‖⁻¹) * ((η₀ / η) * ‖D‖⁻¹) := mul_le_mul_of_nonneg_left hratio hfactor
    _ = _ := by field_simp

private theorem abs_mul_le_average_squares (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

private theorem diagonalResolvent_im_spectral {n : ℕ} (x : UpperEntries n) (i : Fin n) (E η : ℝ) :
    (diagonalResolvent x i E η).im = ∑ k,
      ((symmetricFill_isHermitian x).eigenvectorBasis k i) ^ 2 *
        (η / Complex.normSq (pole (eigenvalue x k) E η)) := by
  rw [diagonalResolvent, resolventEntry, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  let v : ℝ := (symmetricFill_isHermitian x).eigenvectorBasis k i
  change (((v * v : ℝ) : ℂ) / pole (eigenvalue x k) E η).im =
    v ^ 2 * (η / Complex.normSq (pole (eigenvalue x k) E η))
  simp only [div_eq_mul_inv, Complex.im_ofReal_mul, Complex.inv_im, pole_im, neg_neg, pow_two]

/-- `gtestimate`, `decreaseetasum`: the resolvent increment at one energy is
controlled by the diagonal of the resolvent at the larger height. -/
theorem norm_resolventEntry_sub_le {n : ℕ} (x : UpperEntries n) (i j : Fin n) (E : ℝ)
    {η η₀ : ℝ} (hη : 0 < η) (hη₀ : η ≤ η₀) :
    ‖resolventEntry x i j E η - resolventEntry x i j E η₀‖ ≤
      (η₀ / η - 1) * ((diagonalResolvent x i E η₀).im + (diagonalResolvent x j E η₀).im) / 2 := by
  let b := (symmetricFill_isHermitian x).eigenvectorBasis
  let p (k : Fin n) (s : ℝ) := pole (eigenvalue x k) E s
  let A := η₀ / η - 1
  have hA : 0 ≤ A := sub_nonneg.mpr ((le_div_iff₀ hη).2 (by simpa using hη₀))
  have hη₀' := hη.trans_le hη₀
  unfold resolventEntry
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k, ‖((b k i * b k j : ℝ) : ℂ) / p k η - ((b k i * b k j : ℝ) : ℂ) / p k η₀‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k, A * ((b k i) ^ 2 + (b k j) ^ 2) / 2 *
        (η₀ / Complex.normSq (p k η₀)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hcmp := mul_le_mul (abs_mul_le_average_squares (b k i) (b k j))
        (norm_pole_inv_diff (eigenvalue x k) E hη hη₀) (norm_nonneg _)
        (by positivity : 0 ≤ ((b k i) ^ 2 + (b k j) ^ 2) / 2)
      refine hcmp.trans_eq ?_
      change ((b k i) ^ 2 + (b k j) ^ 2) / 2 * (A * (η₀ / Complex.normSq (p k η₀))) = _
      ring
    _ = _ := by
      rw [diagonalResolvent_im_spectral, diagonalResolvent_im_spectral]
      calc
        _ = ∑ k, (A / 2) * ((b k i) ^ 2 * (η₀ / Complex.normSq (p k η₀)) +
            (b k j) ^ 2 * (η₀ / Complex.normSq (p k η₀))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          change (A / 2) * ((∑ k, (b k i) ^ 2 * (η₀ / Complex.normSq (p k η₀))) +
            (∑ k, (b k j) ^ 2 * (η₀ / Complex.normSq (p k η₀)))) =
            A * ((∑ k, (b k i) ^ 2 * (η₀ / Complex.normSq (p k η₀))) +
              (∑ k, (b k j) ^ 2 * (η₀ / Complex.normSq (p k η₀)))) / 2
          ring

/-- `gtestimate`, `decreaseetasum`: decreasing the height by a fixed ratio
amplifies a uniform resolvent entry bound by at most the same ratio. -/
theorem norm_resolventEntry_le_height_ratio {n : ℕ} (x : UpperEntries n) (E : ℝ)
    {η η₀ B : ℝ} (hη : 0 < η) (hη₀ : η ≤ η₀)
    (hB : ∀ i j : Fin n, ‖resolventEntry x i j E η₀‖ ≤ B) (i j : Fin n) :
    ‖resolventEntry x i j E η‖ ≤ (η₀ / η) * B := by
  have hi : (diagonalResolvent x i E η₀).im ≤ B := (Complex.im_le_norm _).trans (hB i i)
  have hj : (diagonalResolvent x j E η₀).im ≤ B := (Complex.im_le_norm _).trans (hB j j)
  have hA : 0 ≤ η₀ / η - 1 := sub_nonneg.mpr ((le_div_iff₀ hη).2 (by simpa using hη₀))
  calc
    _ ≤ ‖resolventEntry x i j E η - resolventEntry x i j E η₀‖ +
        ‖resolventEntry x i j E η₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (resolventEntry x i j E η - resolventEntry x i j E η₀) (resolventEntry x i j E η₀)
    _ ≤ (η₀ / η - 1) * ((diagonalResolvent x i E η₀).im + (diagonalResolvent x j E η₀).im) / 2 + B :=
      add_le_add (norm_resolventEntry_sub_le x i j E hη hη₀) (hB i j)
    _ ≤ (η₀ / η - 1) * (B + B) / 2 + B := by gcongr
    _ = _ := by ring

private theorem norm_pole_inv_le (x E : ℝ) {η : ℝ} (hη : 0 < η) :
    ‖(pole x E η)⁻¹‖ ≤ η⁻¹ := by
  have hηd : η ≤ ‖pole x E η‖ := by
    simpa [pole_im, abs_of_pos hη] using Complex.abs_im_le_norm (pole x E η)
  rw [norm_inv, ← one_div, ← one_div]
  exact one_div_le_one_div_of_le hη hηd

/-- `gvcompare`: every entry of the real symmetric resolvent is bounded by the
reciprocal height, without any distributional assumption. -/
theorem norm_resolventEntry_le_inv_height {n : ℕ} (x : UpperEntries n) (i j : Fin n)
    (E : ℝ) {η : ℝ} (hη : 0 < η) : ‖resolventEntry x i j E η‖ ≤ η⁻¹ := by
  let b := (symmetricFill_isHermitian x).eigenvectorBasis
  have hrow (i : Fin n) : ∑ k, (b k i) ^ 2 = 1 := by
    simpa [EuclideanSpace.inner_single_right, PiLp.norm_single] using
      b.sum_sq_inner_right (EuclideanSpace.single i (1 : ℝ))
  unfold resolventEntry
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k, (((b k i) ^ 2 + (b k j) ^ 2) / 2) * η⁻¹ := by
      refine Finset.sum_le_sum fun k _ => ?_
      change ‖((b k i * b k j : ℝ) : ℂ) / pole (eigenvalue x k) E η‖ ≤ _
      rw [div_eq_mul_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (abs_mul_le_average_squares (b k i) (b k j))
        (norm_pole_inv_le (eigenvalue x k) E hη) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, hrow, hrow]
      ring

end LevyProbe
