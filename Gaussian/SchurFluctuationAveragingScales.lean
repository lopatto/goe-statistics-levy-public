module

public import Gaussian.SchurFluctuationAveragingWeights
public import Gaussian.ClosedCharacteristic

/-! Characteristic pole weights in second-moment fluctuation averaging. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace LevyProbe

private theorem norm_averagingInversePole_le_inv_im {n : ℕ} (d : Fin n → ℝ)
    {w : ℂ} (hw : 0 < w.im) (i : Fin n) :
    ‖inversePole d w i‖ ≤ w.im⁻¹ := by
  unfold inversePole
  rw [norm_inv]
  apply inv_anti₀ hw
  have h := Complex.abs_im_le_norm ((d i : ℂ) - w)
  rwa [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hw] at h

/-- For `universalityperturbation2`, the upper imaginary trace bounds the
quadratic and quartic masses of the characteristic poles. -/
theorem averagingInversePole_weight_bounds {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ)
    {w : ℂ} (hw : 0 < w.im) {A : ℝ} (hA : (stieltjesVector d w).im ≤ A) :
    (∑ i, ‖inversePole d w i‖^2) ≤ A * (n : ℝ) / w.im ∧
      (∑ i, ‖inversePole d w i‖^4) ≤ A * (n : ℝ) / w.im^3 := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hIm : (stieltjesVector d w).im =
      (w.im / (n : ℝ)) * (∑ i, ‖inversePole d w i‖^2) := by
    rw [stieltjesVector_im, Fintype.card_fin]
    simp_rw [← Complex.normSq_eq_norm_sq, inversePole, Complex.normSq_inv,
      div_eq_mul_inv, ← Finset.mul_sum]
    ring
  rw [hIm] at hA
  have hSq : (∑ i, ‖inversePole d w i‖^2) ≤ A * (n : ℝ) / w.im := by
    apply (le_div_iff₀ hw).2
    calc
      _ = ((w.im / (n : ℝ)) * (∑ i, ‖inversePole d w i‖^2)) * n := by
        field_simp [hN.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hA hN.le
  refine ⟨hSq, ?_⟩
  calc
    _ ≤ ∑ i, (w.im⁻¹)^2 * ‖inversePole d w i‖^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_averagingInversePole_le_inv_im d hw i) 2
      calc
        _ = ‖inversePole d w i‖^2 * ‖inversePole d w i‖^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ ≤ (w.im⁻¹)^2 * (A * (n : ℝ) / w.im) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hSq (sq_nonneg _)
    _ = _ := by field_simp [hw.ne']

private theorem averagingSchurScale_le {n η v s A M K : ℝ}
    (hn : 0 < n) (hη : 0 < η) (hηv : η ≤ v)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K) :
    (K * (s/n)^2 * (n*M/η)) * (A/(n*v^3)) +
        (K * (s/n)^2 * (η⁻¹)^2) * (A/v)^2 ≤
      K*A*(M+A)*(s/(n*η*v))^2 := by
  have hv := hη.trans_le hηv
  calc
    _ = K*A*M*(s/(n*η*v))^2*(η/v) + K*A^2*(s/(n*η*v))^2 := by
      field_simp [hn.ne', hη.ne', hv.ne']
    _ ≤ K*A*M*(s/(n*η*v))^2 + K*A^2*(s/(n*η*v))^2 :=
      add_le_add (mul_le_of_le_one_right (by positivity) ((div_le_one hv).2 hηv)) le_rfl
    _ = _ := by ring

/-- For `universalityperturbation2`, combine a diagonal Ward moment and
two-deletion covariance bound at the normalized characteristic scale. -/
theorem integral_norm_sq_weightedPoleAverage_le {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) (μ : Measure Ω)
    (X : Fin n → Ω → ℂ) (hX : ∀ i, MemLp (X i) 2 μ)
    (d : Fin n → ℝ) {w : ℂ} {s η A M K : ℝ}
    (hη : 0 < η) (hηw : η ≤ w.im) (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hTrace : (stieltjesVector d w).im ≤ A)
    (hDiag : ∀ i, (∫ ω, ‖X i ω‖^2 ∂μ) ≤ K * (s/(n : ℝ))^2 * ((n : ℝ)*M/η))
    (hCov : ∀ i j, i ≠ j → ‖∫ ω, star (X i ω) * X j ω ∂μ‖ ≤
      K * (s/(n : ℝ))^2 * (η⁻¹)^2) :
    (∫ ω, ‖∑ i, ((inversePole d w i)^2 / (n : ℂ)) * X i ω‖^2 ∂μ) ≤
      K*A*(M+A)*(s/((n : ℝ)*η*w.im))^2 := by
  let c (i : Fin n) := (inversePole d w i)^2 / (n : ℂ)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hw := hη.trans_le hηw
  obtain ⟨h₂, h₄⟩ := averagingInversePole_weight_bounds hn d hw hTrace
  have hc (i : Fin n) : ‖c i‖ = ‖inversePole d w i‖^2 / (n : ℝ) := by
    simp only [c, norm_div, norm_pow, Complex.norm_natCast]
  have hc₁ : (∑ i, ‖c i‖) ≤ A/w.im := by
    simp_rw [hc]
    rw [← Finset.sum_div]
    calc
      _ ≤ (A*(n : ℝ)/w.im)/(n : ℝ) := div_le_div_of_nonneg_right h₂ hnR.le
      _ = _ := by field_simp [hnR.ne', hw.ne']
  have hc₂ : (∑ i, ‖c i‖^2) ≤ A/((n : ℝ)*w.im^3) := by
    simp_rw [hc, div_pow, ← pow_mul]
    rw [← Finset.sum_div]
    calc
      _ ≤ (A*(n : ℝ)/w.im^3)/(n : ℝ)^2 := div_le_div_of_nonneg_right h₄ (sq_nonneg _)
      _ = _ := by field_simp [hnR.ne', hw.ne']
  refine (integral_norm_sq_weightedSum_le μ X c hX (by positivity) hDiag hCov).trans ?_
  have hc₀ : 0 ≤ ∑ i, ‖c i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine (add_le_add (mul_le_mul_of_nonneg_left hc₂ (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀ hc₁ 2) (by positivity))).trans ?_
  exact averagingSchurScale_le hnR hη hηw hA hM hK

/-- A subordination height bounded below by a multiple of the variance time
turns the characteristic bound into the microscopic height scale. -/
theorem schurScale_le_microscopicScale {n η v s c : ℝ}
    (hn : 0 < n) (hη : 0 < η) (hv : 0 < v) (hs : 0 ≤ s) (hc : 0 < c)
    (hcv : c*s ≤ v) :
    (s/(n*η*v))^2 ≤ ((c*n*η)⁻¹)^2 := by
  apply pow_le_pow_left₀ (by positivity)
  rw [show s/(n*η*v) = (s/v)/(n*η) by ring,
    show (c*n*η)⁻¹ = c⁻¹/(n*η) by ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (div_le_iff₀ hv).2 (by
    have h := mul_le_mul_of_nonneg_left hcv (inv_pos.mpr hc).le
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h
    exact h)

end LevyProbe
