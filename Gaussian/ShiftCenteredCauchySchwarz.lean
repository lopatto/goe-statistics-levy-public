module

public import Gaussian.ShiftCauchySchwarz
public import Gaussian.ShiftCenteredSecondMoment

/-! Cauchy–Schwarz on an exact ensemble covariance needs no extra
constant for centering the second factor. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- A possibly unbounded square-integrable weight can be paired with
an ensemble-centered complex observable at its full root second moment. -/
theorem norm_integral_mul_sub_mean_le_sqrt_secondMoments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W U : Ω → ℂ} (hW : MemLp W 2 μ) (hU : MemLp U 2 μ) :
    ‖∫ w, W w*(U w-(∫ v, U v ∂μ)) ∂μ‖ ≤
      Real.sqrt (∫ w, ‖W w‖^2 ∂μ)*Real.sqrt (∫ w, ‖U w‖^2 ∂μ) := by
  let V (w : Ω) := U w-(∫ v, U v ∂μ)
  have hV : MemLp V 2 μ := hU.sub (memLp_const _)
  have h := norm_integral_le_sqrt_integral_sq_mul_of_bound hW hV
    (Z := fun w => W w*V w) (ae_of_all _ fun w => (norm_mul (W w) (V w)).le)
  have hVb : (∫ w, ‖V w‖^2 ∂μ) ≤ ∫ w, ‖U w‖^2 ∂μ := by
    simpa only [sub_zero,V] using integral_norm_sq_sub_mean_le_sub_const hU (0:ℂ)
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVb) (Real.sqrt_nonneg _))

end LevyProbe
