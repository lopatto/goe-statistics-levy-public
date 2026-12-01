module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L2Space

/-! Cauchy–Schwarz retains the square root of the measured exceptional
probability in the fourth-order Schur remainder. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- A nonnegative square-integrable variable over a restricted event is
bounded by its full root second moment times the root event probability. -/
theorem setIntegral_le_sqrt_integral_sq_mul_measureReal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (hf₀ : ∀ w, 0 ≤ f w)
    (hSq : Integrable (fun w => f w^2) μ) (S : Set Ω) :
    (∫ w in S, f w ∂μ) ≤ Real.sqrt (∫ w, f w^2 ∂μ)*Real.sqrt (μ.real S) := by
  have hSub : (∫ w in S, f w^2 ∂μ) ≤ ∫ w, f w^2 ∂μ :=
    setIntegral_le_integral hSq (ae_of_all _ fun _ => sq_nonneg _)
  have hLp : MemLp f 2 (μ.restrict S) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hSq.integrableOn
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict S) Real.HolderConjugate.two_two
    (show 0 ≤ᵐ[μ.restrict S] f from ae_of_all _ hf₀)
    (show 0 ≤ᵐ[μ.restrict S] (fun _ : Ω => (1:ℝ)) from ae_of_all _ fun _ => zero_le_one)
    (by simpa only [ENNReal.ofReal_ofNat] using hLp)
    (by simpa only [ENNReal.ofReal_ofNat] using
      (memLp_const (μ := μ.restrict S) (p := 2) (1:ℝ)))
  simp only [mul_one,Real.rpow_two,one_pow,← Real.sqrt_eq_rpow,setIntegral_const,smul_eq_mul] at hH
  exact hH.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hSub) (Real.sqrt_nonneg _))

/-- The exceptional fourth moment of a complex Schur denominator is
controlled by its eighth moment and the measured exceptional probability. -/
theorem setIntegral_norm_pow_four_le_sqrt_eighth_moment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {D : Ω → ℂ} (hD : Measurable D)
    (h₈ : Integrable (fun w => ‖D w‖^8) μ) (S : Set Ω) :
    (∫ w in S, ‖D w‖^4 ∂μ) ≤ Real.sqrt (∫ w, ‖D w‖^8 ∂μ)*Real.sqrt (μ.real S) := by
  have hPow (w : Ω) : (‖D w‖^4)^2 = ‖D w‖^8 := by
    rw [← pow_mul]
  have hSq : Integrable (fun w => (‖D w‖^4)^2) μ := by simpa only [hPow] using h₈
  simpa only [hPow] using setIntegral_le_sqrt_integral_sq_mul_measureReal
    (hD.norm.pow_const 4) (fun w => pow_nonneg (norm_nonneg _) 4) hSq S

end LevyProbe
