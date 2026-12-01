module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Moving the centering across an integrable ensemble covariance. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- Centering can be moved from the resolved statistic to a bounded
test in an ensemble covariance. -/
theorem integral_mul_sub_mean_eq_sub_mean_mul
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P X : Ω → ℂ} (hP : Integrable P μ) (hX : Integrable X μ)
    (hPX : Integrable (fun w => P w*X w) μ) :
    (∫ w, P w*(X w-(∫ v, X v ∂μ)) ∂μ) =
      ∫ w, (P w-(∫ v, P v ∂μ))*X w ∂μ := by
  simp_rw [mul_sub,sub_mul]
  rw [integral_sub hPX (hP.mul_const _),integral_sub hPX (hX.const_mul _),
    integral_mul_const,integral_const_mul]

end LevyProbe
