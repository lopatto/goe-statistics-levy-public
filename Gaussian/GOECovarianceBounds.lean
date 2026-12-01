module

public import Gaussian.ShiftHelfferCentered

/-! The untilted, centered version of the GOE loop-equation error bound.
It keeps the characteristic function as a bounded weight throughout. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- Bilinear covariance of complex observations, with no complex conjugation. -/
def complexBilinearCovariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W X : Ω → ℂ) : ℂ :=
  (∫ w, W w * X w ∂μ) - (∫ w, W w ∂μ) * ∫ w, X w ∂μ

/-- A bounded unit weight can increase the first absolute moment by at most
a factor of two under bilinear centering. -/
theorem norm_complexBilinearCovariance_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W X : Ω → ℂ}
    (hX : Integrable X μ) (hWb : ∀ w, ‖W w‖ ≤ 1) :
    ‖complexBilinearCovariance μ W X‖ ≤ 2 * ∫ w, ‖X w‖ ∂μ := by
  have hWeighted :
      ‖∫ w, W w * X w ∂μ‖ ≤ ∫ w, ‖X w‖ ∂μ :=
    norm_integral_le_of_norm_le hX.norm (ae_of_all _ fun w => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hWb w))
  have hW : ‖∫ w, W w ∂μ‖ ≤ 1 := by
    simpa using (norm_integral_le_of_norm_le_const (μ := μ) (f := W) (C := 1) (ae_of_all _ hWb))
  unfold complexBilinearCovariance
  calc
    _ ≤ ‖∫ w, W w * X w ∂μ‖ + ‖∫ w, W w ∂μ‖ * ‖∫ w, X w ∂μ‖ := by
      simpa only [norm_mul] using
        (norm_sub_le (∫ w, W w * X w ∂μ) ((∫ w, W w ∂μ) * ∫ w, X w ∂μ))
    _ ≤ (∫ w, ‖X w‖ ∂μ) + 1 * ∫ w, ‖X w‖ ∂μ := by
      exact add_le_add hWeighted (mul_le_mul hW (norm_integral_le_integral_norm X)
        (norm_nonneg _) zero_le_one)
    _ = _ := by ring

/-- Bilinear centering cancels a deterministic right-hand observation. -/
theorem complexBilinearCovariance_sub_const_right {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W X : Ω → ℂ}
    (hX : Integrable X μ) (hW : Measurable W) (hWb : ∀ w, ‖W w‖ ≤ 1) (c : ℂ) :
    complexBilinearCovariance μ W (fun w => X w - c) = complexBilinearCovariance μ W X := by
  have hWI : Integrable W μ :=
    (integrable_const (1 : ℝ)).mono' hW.aestronglyMeasurable (ae_of_all _ hWb)
  have hWX : Integrable (fun w => W w * X w) μ :=
    hX.bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWb)
  unfold complexBilinearCovariance
  simp_rw [mul_sub]
  rw [integral_sub hWX (hWI.mul_const _), integral_sub hX (integrable_const _),
    integral_mul_const, integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- The loop equation with a unit bounded weight gives its leading term and
an absolute remainder in terms of three untilted discrepancy moments. -/
theorem norm_complexBilinearCovariance_sub_loop_main_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W X V Y : Ω → ℂ} (hW : Measurable W) (hWb : ∀ w, ‖W w‖ ≤ 1)
    (hX : Integrable (fun w => X w ^ 2) μ) (hV : Integrable V μ) (hY : Integrable Y μ)
    {b c r q₀ : ℂ} (hb : b ≠ 0)
    (hLoop : b * complexBilinearCovariance μ W X =
      -complexBilinearCovariance μ W (fun w => X w ^ 2) -
      c * complexBilinearCovariance μ W V + r * ∫ w, W w * (q₀ + Y w) ∂μ) :
    ‖complexBilinearCovariance μ W X - (r / b) * (∫ w, W w ∂μ) * q₀‖ ≤
      ‖b‖⁻¹ * (2 * (∫ w, ‖X w‖ ^ 2 ∂μ) +
        2 * ‖c‖ * (∫ w, ‖V w‖ ∂μ) + ‖r‖ * ∫ w, ‖Y w‖ ∂μ) := by
  have hWI : Integrable W μ :=
    (integrable_const (1 : ℝ)).mono' hW.aestronglyMeasurable (ae_of_all _ hWb)
  have hWY : Integrable (fun w => W w * Y w) μ :=
    hY.bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWb)
  have hSplit : (∫ w, W w * (q₀ + Y w) ∂μ) =
      (∫ w, W w ∂μ) * q₀ + ∫ w, W w * Y w ∂μ := by
    simp_rw [mul_add]
    rw [integral_add (hWI.mul_const _) hWY, integral_mul_const]
  have hEq : complexBilinearCovariance μ W X - (r / b) * (∫ w, W w ∂μ) * q₀ =
      b⁻¹ * (-complexBilinearCovariance μ W (fun w => X w ^ 2) -
        c * complexBilinearCovariance μ W V + r * ∫ w, W w * Y w ∂μ) := by
    calc
      _ = b⁻¹ * (b * complexBilinearCovariance μ W X -
          r * ((∫ w, W w ∂μ) * q₀)) := by field_simp [hb]
      _ = _ := by rw [hLoop, hSplit]; ring
  have hWT : ‖∫ w, W w * Y w ∂μ‖ ≤ ∫ w, ‖Y w‖ ∂μ :=
    norm_integral_le_of_norm_le hY.norm (ae_of_all _ fun w => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hWb w))
  have hXB : ‖complexBilinearCovariance μ W (fun w => X w ^ 2)‖ ≤
      2 * ∫ w, ‖X w‖ ^ 2 ∂μ := by
    simpa only [norm_pow] using norm_complexBilinearCovariance_le hX hWb
  have hVB := norm_complexBilinearCovariance_le hV hWb
  rw [hEq, norm_mul, norm_inv]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (norm_nonneg _))
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul]
    calc
      _ ≤ 2 * (∫ w, ‖X w‖ ^ 2 ∂μ) + ‖c‖ * (2 * ∫ w, ‖V w‖ ∂μ) :=
        add_le_add hXB (mul_le_mul_of_nonneg_left hVB (norm_nonneg _))
      _ = _ := by ring
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hWT (norm_nonneg _)

end LevyProbe
