module

public import Gaussian.ShortRangeComparisonInitialMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The conserved peak and scalar errors on the initial averaging scale. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators

namespace LevyProbe

/-- The normalized squared norm of the selected kernel column is
bounded by its pointwise peak because its normalized mass is one. -/
theorem shortRangeComparisonKernelWeight_scaled_normSq_le
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (left right radius : ℕ) {scale amplitude : ℝ} (hScale : 0 ≤ scale) (hAmplitude : 0 ≤ amplitude)
    (hNormalize : scale * amplitude = 1) (source : Fin n) {t : ℝ} (ht : t ∈ Icc start last)
    (ω : Ω) {peak : ℝ} :
    let w := shortRangeComparisonKernelWeight path left right radius scale amplitude source t ω
    (∀ i, w i ≤ peak) → scale * (∑ i, (w i)^2) ≤ peak := by
  intro w hPeak
  have hW := shortRangeComparisonKernelWeight_nonneg_sum path left right radius hScale hAmplitude source ht ω
  calc
    _ ≤ scale * (∑ i, peak * w i) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hPeak i) (hW.1 i)) hScale
    _ = peak * (scale * (∑ i, w i)) := by rw [← Finset.mul_sum]; ring
    _ = peak := by rw [show (∑ i, w i) = amplitude from hW.2,hNormalize,mul_one]

/-- The row quadrature and squared tail contributions to the auxiliary
initial mean have the same scales as the dissipation error. -/
theorem shortRangeComparison_initial_mean_error_le
    {N s₀ s₁ ℓ K rowError tailMass expClock peakNorm : ℝ} (hN : 0 < N)
    (h₀ : 0 < s₀) (h₀₁ : s₀ ≤ s₁) (hSize : 1 ≤ N * s₀) (hℓ : N * s₁ ≤ ℓ)
    (hK : 1 ≤ K) (hR₀ : 0 ≤ rowError) (hT₀ : 0 ≤ tailMass) (hE₀ : 0 ≤ expClock)
    (hP₀ : 0 ≤ peakNorm) (hR : rowError ≤ K / (N * s₀)) (hT : tailMass ≤ K * (N * s₀ / ℓ))
    (hE : expClock ≤ K) (hP : peakNorm ≤ K / s₁) :
    ((4 * (1 + rowError) * (2 * s₀ * expClock)) / s₁ +
      (4 * (rowError + tailMass)^2 + 2 * tailMass^2)) * peakNorm ≤
        (34 * K^3 / s₁) * ((Real.sqrt (N * s₀))⁻¹ + s₀ / s₁) := by
  let y := N * s₀
  let B := (Real.sqrt y)⁻¹
  let r := s₀ / s₁
  have h₁ : 0 < s₁ := h₀.trans_le h₀₁
  have hy : 0 < y := mul_pos hN h₀
  have hℓ₀ : 0 < ℓ := (mul_pos hN h₁).trans_le hℓ
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hB : 0 ≤ B := by unfold B; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have hYInv : (y^2)⁻¹ ≤ B := by
    have hSqrt₁ : (1 : ℝ) ≤ Real.sqrt y := by
      have q := Real.sqrt_le_sqrt hSize
      rwa [Real.sqrt_one] at q
    have hSqrt : Real.sqrt y ≤ y := by
      have q := mul_le_mul_of_nonneg_left hSqrt₁ (Real.sqrt_nonneg y)
      rw [mul_one,← pow_two,Real.sq_sqrt hy.le] at q
      exact q
    have hy₂ : y ≤ y^2 := by
      rw [pow_two]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hSize hy.le
    exact (inv_le_inv₀ (sq_pos_of_pos hy) (Real.sqrt_pos_of_pos hy)).mpr (hSqrt.trans hy₂)
  have hRowCap : rowError ≤ K := hR.trans ((div_le_iff₀ hy).mpr (by
    have q : K * 1 ≤ K * y := mul_le_mul_of_nonneg_left hSize hK₀
    rwa [mul_one] at q))
  have hEn : (4 * (1 + rowError) * (2 * s₀ * expClock)) / s₁ ≤ 16 * K^2 * r := by
    have hR' : 1 + rowError ≤ 2 * K := by linarith only [hK,hRowCap]
    have hStep : (1 + rowError) * expClock ≤ (2 * K) * K :=
      mul_le_mul hR' hE hE₀ (by positivity)
    have q := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hStep (by positivity : 0 ≤ 8 * s₀)) h₁.le
    unfold r
    simp only [div_eq_mul_inv] at q ⊢
    nlinarith only [q]
  have hRowSq : rowError^2 ≤ K^2 * B := by
    calc
      _ ≤ (K / y)^2 := (sq_le_sq₀ hR₀ (by positivity)).mpr hR
      _ = K^2 * (y^2)⁻¹ := by rw [div_pow,div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left hYInv (sq_nonneg _)
  have hTailRatio : y / ℓ ≤ r := by
    refine (div_le_div_of_nonneg_left hy.le (mul_pos hN h₁) hℓ).trans_eq ?_
    unfold y r
    field_simp [hN.ne',h₁.ne']
  have hr₁ : r ≤ 1 := (div_le_one h₁).mpr h₀₁
  have hTailSq : tailMass^2 ≤ K^2 * r := by
    have hT' := hT.trans (mul_le_mul_of_nonneg_left hTailRatio hK₀)
    calc
      _ ≤ (K * r)^2 := (sq_le_sq₀ hT₀ (by positivity)).mpr hT'
      _ = K^2 * r^2 := mul_pow _ _ 2
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by rw [pow_two]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hr₁ hr) (sq_nonneg _)
  have hNorm : 4 * (rowError + tailMass)^2 + 2 * tailMass^2 ≤ 8 * K^2 * B + 10 * K^2 * r := by
    nlinarith only [hRowSq,hTailSq,sq_nonneg (rowError-tailMass)]
  have hCoeff : (4 * (1 + rowError) * (2 * s₀ * expClock)) / s₁ +
      (4 * (rowError + tailMass)^2 + 2 * tailMass^2) ≤ 34 * K^2 * (B + r) := by
    nlinarith only [hEn,hNorm,mul_nonneg (sq_nonneg K) hB,mul_nonneg (sq_nonneg K) hr]
  calc
    _ ≤ (34 * K^2 * (B + r)) * (K / s₁) := mul_le_mul hCoeff hP hP₀ (by positivity)
    _ = _ := by unfold B r y; simp only [div_eq_mul_inv]; ring

end LevyProbe
