module

public import Gaussian.DeformedShiftDeletionContourL2
public import Gaussian.DeformedShiftMinorPhase
public import Gaussian.GOESpectralPhase

/-! The cavity phase expectation can be replaced by the actual centered
characteristic function using the same deletion variance as T1 and T2. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace LevyProbe

/-- The phase difference costs the true deleted statistic at the
original characteristic frequency. -/
theorem norm_deformedShiftMinorPhase_sub_shiftSpectralPhase_le
    {n : ℕ} (μ : Measure (UpperEntries n)) (f : ℝ → ℝ) (i : Fin n) (s : ℝ) (w : UpperEntries n) :
    ‖deformedShiftMinorPhase μ f i s w-shiftSpectralPhase μ f s w‖ ≤
      |s| * |deformedShiftDeletionStatistic μ f i w| := by
  rw [norm_sub_rev]
  let X := centeredShiftSpectralStatistic μ f w
  let Y := centeredShiftSpectralStatistic (μ.map (zeroSites · {i})) f (zeroSites w {i})
  change ‖Complex.exp (Complex.ofReal (s*X)*Complex.I)-
    Complex.exp (Complex.ofReal (s*Y)*Complex.I)‖ ≤ |s| * |X-Y|
  exact (norm_exp_real_mul_I_sub_le (s*X) (s*Y)).trans_eq (by rw [← mul_sub,abs_mul])

/-- The actual minor phase average differs from the centered
characteristic function by frequency times the L² deletion scale. -/
theorem norm_integral_deformedShiftMinorPhase_sub_charFun_le
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Continuous f) (hfS : HasCompactSupport f) (i : Fin n) (s : ℝ) :
    ‖(∫ w, deformedShiftMinorPhase μ f i s w ∂μ)-
      charFun (μ.map (centeredShiftSpectralStatistic μ f)) s‖ ≤
      |s| * Real.sqrt (∫ w, (deformedShiftDeletionStatistic μ f i w)^2 ∂μ) := by
  let P := deformedShiftMinorPhase μ f i s
  let W := shiftSpectralPhase μ f s
  let Δ := deformedShiftDeletionStatistic μ f i
  have hP : Integrable P μ := (integrable_const (1:ℝ)).mono'
    (measurable_deformedShiftMinorPhase μ hf.measurable i s).aestronglyMeasurable
    (ae_of_all _ fun w => (norm_deformedShiftMinorPhase μ f i s w).le)
  have hW : Integrable W μ := (integrable_const (1:ℝ)).mono'
    (measurable_shiftSpectralPhase μ hf.measurable s).aestronglyMeasurable
    (ae_of_all _ fun w => (norm_shiftSpectralPhase μ f s w).le)
  obtain ⟨M,hM,hΔ⟩ := exists_abs_deformedShiftDeletionStatistic_le (μ := μ) i hf hfS
  have hΔI : Integrable Δ μ := (integrable_const M).mono'
    (measurable_deformedShiftDeletionStatistic μ hf.measurable i).aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hΔ w)
  rw [← integral_shiftSpectralPhase_eq_charFun μ hf.measurable s]
  change ‖(∫ w, P w ∂μ)-(∫ w, W w ∂μ)‖ ≤ _
  rw [← integral_sub hP hW]
  calc
    _ ≤ ∫ w, |s| * |Δ w| ∂μ := norm_integral_le_of_norm_le (hΔI.abs.const_mul _)
      (ae_of_all _ fun w => norm_deformedShiftMinorPhase_sub_shiftSpectralPhase_le μ f i s w)
    _ = |s| * ∫ w, |Δ w| ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_abs_deformedShiftDeletionStatistic_le_sqrt_integral_sq i hf hfS)
      (abs_nonneg _)

end LevyProbe
