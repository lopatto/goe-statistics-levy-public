module

public import Gaussian.ShiftCenteredSecondMoment

/-! Square-normalized real tilts implement the second-moment version
of the phase deletion contour estimate. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- A bounded real statistic has a bounded real-valued square-normalized
complex tilt that attains its square mean. -/
theorem exists_real_squareNormalizedTilt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) {B : ℝ} (hB : 0 ≤ B) (hXB : ∀ w, |X w| ≤ B) :
    ∃ (W : Ω → ℂ) (M : ℝ), 0 ≤ M ∧ Measurable W ∧
      (∀ w, (W w).im = 0 ∧ ‖W w‖ ≤ M) ∧ (∫ w, ‖W w‖^2 ∂μ) ≤ 1 ∧
        (∫ w, W w*Complex.ofReal (X w) ∂μ) = Complex.ofReal (Real.sqrt (∫ w, (X w)^2 ∂μ)) := by
  let σ := Real.sqrt (∫ w, (X w)^2 ∂μ)
  have hσ₀ : 0 ≤ σ := Real.sqrt_nonneg _
  by_cases hσ : σ = 0
  · refine ⟨fun _ => 0,0,le_rfl,measurable_const,fun _ => by simp,by simp,?_⟩
    change _ = Complex.ofReal σ
    simp [hσ]
  have hσp : 0 < σ := lt_of_le_of_ne hσ₀ (Ne.symm hσ)
  have hσ₂ : σ^2 = ∫ w, (X w)^2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  let W (w : Ω) := Complex.ofReal (X w/σ)
  have hW : Measurable W := Complex.continuous_ofReal.measurable.comp (hX.div_const σ)
  have hWb (w : Ω) : (W w).im = 0 ∧ ‖W w‖ ≤ B/σ := by
    constructor
    · exact Complex.ofReal_im _
    · rw [show W w = Complex.ofReal (X w/σ) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hσp]
      exact div_le_div_of_nonneg_right (hXB w) hσ₀
  refine ⟨W,B/σ,div_nonneg hB hσ₀,hW,hWb,?_ ,?_⟩
  · have hEq (w : Ω) : ‖W w‖^2 = (X w)^2*(σ^2)⁻¹ := by
      simp only [W,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_eq_mul_inv,mul_pow,inv_pow]
    simp_rw [hEq]
    rw [integral_mul_const,← hσ₂,mul_inv_cancel₀ (pow_ne_zero _ hσ)]
  · have hEq (w : Ω) : W w*Complex.ofReal (X w) = Complex.ofReal ((X w)^2*σ⁻¹) := by
      simp only [W,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_div]
      ring
    simp_rw [hEq,integral_complex_ofReal,integral_mul_const]
    change Complex.ofReal ((∫ w, (X w)^2 ∂μ)*σ⁻¹) = Complex.ofReal σ
    rw [← hσ₂]
    congr 1
    field_simp [hσ]

end LevyProbe
