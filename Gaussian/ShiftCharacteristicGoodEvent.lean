module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Quantitative transfer across equality on a spectral localization event. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- If two integrable quantities coincide on the good event, only the
complement contributes to their difference of expectations. -/
theorem norm_integral_sub_le_of_eqOn
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F G : Ω → E} (hF : Integrable F μ)
    (hG : Integrable G μ) {S : Set Ω} (hS : MeasurableSet S)
    (hEq : EqOn F G S) {B : ℝ} (hB : ∀ w, ‖F w-G w‖ ≤ B) :
    ‖(∫ w, F w ∂μ)-(∫ w, G w ∂μ)‖ ≤ B*μ.real Sᶜ := by
  have hI : Integrable (fun w => F w-G w) μ := hF.sub hG
  have hZero : (∫ w in S, F w-G w ∂μ) = 0 := by
    calc
      _ = ∫ _w in S, (0 : E) ∂μ := setIntegral_congr_fun hS
        (fun w hw => sub_eq_zero.mpr (hEq hw))
      _ = _ := by simp
  rw [← integral_sub hF hG, ← integral_add_compl hS hI, hZero, zero_add]
  calc
    _ ≤ ∫ _w in Sᶜ, B ∂μ :=
      norm_integral_le_of_norm_le (integrable_const B) (ae_of_all _ hB)
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- Equality of real statistics off an exceptional event gives a
frequency-independent characteristic-function error. -/
theorem norm_charFun_map_sub_le_of_eqOn
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F G : Ω → ℝ} (hF : Measurable F) (hG : Measurable G)
    {S : Set Ω} (hS : MeasurableSet S) (hEq : EqOn F G S) (s : ℝ) :
    ‖charFun (μ.map F) s-charFun (μ.map G) s‖ ≤ 2*μ.real Sᶜ := by
  let E (x : ℝ) := Complex.exp ((s : ℂ)*(x : ℂ)*Complex.I)
  have hE : Continuous E := by unfold E; fun_prop
  have hN (x : ℝ) : ‖E x‖ = 1 := by
    simpa only [E, Complex.ofReal_mul] using Complex.norm_exp_ofReal_mul_I (s*x)
  have hI (U : Ω → ℝ) (hU : Measurable U) : Integrable (fun w => E (U w)) μ :=
    (integrable_const (1 : ℝ)).mono' (hE.measurable.comp hU).aestronglyMeasurable
      (ae_of_all _ fun w => (hN _).le)
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hF.aemeasurable hE.measurable.aestronglyMeasurable,
    integral_map hG.aemeasurable hE.measurable.aestronglyMeasurable]
  apply norm_integral_sub_le_of_eqOn (hI F hF) (hI G hG) hS
  · exact fun _ hw => congrArg E (hEq hw)
  · intro w
    exact (norm_sub_le _ _).trans_eq (by rw [hN,hN]; norm_num)

end LevyProbe
