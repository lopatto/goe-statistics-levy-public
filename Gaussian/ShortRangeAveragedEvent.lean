module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith

/-! Averaging a family of high-probability estimates indexed by the smoothing start time. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory Function
open scoped ENNReal

namespace LevyProbe

variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]

/-- `universalityperturbation2`: if each section of a measurable bad
set has probability at most `ε`, Markov's inequality bounds the
probability that its averaged measure is at least `threshold`. -/
theorem measure_averaged_bad_event_le (ν : Measure T) (μ : Measure Ω)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (bad : Set (T × Ω)) (hBad : MeasurableSet bad)
    {ε threshold : ℝ≥0∞} (hThreshold : threshold ≠ 0) (hFinite : threshold ≠ ⊤)
    (hSection : ∀ t, μ ((fun ω => (t, ω)) ⁻¹' bad) ≤ ε) :
    μ {ω | threshold ≤ ∫⁻ t, bad.indicator 1 (t, ω) ∂ν} ≤ ε / threshold := by
  let f := bad.indicator (1 : T × Ω → ℝ≥0∞)
  let X (ω : Ω) := ∫⁻ t, f (t, ω) ∂ν
  have hF : Measurable f := measurable_const.indicator hBad
  have hX : Measurable X := hF.lintegral_prod_left'
  have hFirst (t : T) : (∫⁻ ω, f (t, ω) ∂μ) = μ ((fun ω => (t, ω)) ⁻¹' bad) := by
    have hPre : MeasurableSet ((fun ω : Ω => (t, ω)) ⁻¹' bad) :=
      (measurable_const.prodMk measurable_id) hBad
    convert lintegral_indicator_one (μ := μ) hPre using 1
    congr 1
  have hMass : (∫⁻ ω, X ω ∂μ) ≤ ε := by
    have hSwap := lintegral_lintegral_swap (μ := ν) (ν := μ) (f := fun t ω => f (t, ω)) hF.aemeasurable
    unfold X
    rw [← hSwap]
    calc
      _ ≤ ∫⁻ _t : T, ε ∂ν := lintegral_mono fun t => (hFirst t).trans_le (hSection t)
      _ = _ := by simp
  exact (meas_ge_le_lintegral_div hX.aemeasurable hThreshold hFinite).trans (ENNReal.div_le_div_right hMass _)

/-- `universalityperturbation2`: integrating inequalities with
parameter-dependent exceptional events still gives an overwhelming
probability estimate. The additional failure probability is the
section failure bound multiplied by the ratio of the rough envelope
to the desired error (LSY v4 Appendix E, Lemma E.1). -/
theorem measure_integral_le_of_section_probability (ν : Measure T) (μ : Measure Ω)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (X Y : T × Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (good : Set Ω) {ε₀ ε : ℝ≥0∞}
    (hGood : μ goodᶜ ≤ ε₀) {M slack : ℝ} (hM : 0 < M) (hSlack : 0 < slack)
    (hGlobal : ∀ ω ∈ good, ∀ t, X (t, ω) ≤ M) (hYNonneg : ∀ t ω, 0 ≤ Y (t, ω))
    (hXInt : ∀ ω ∈ good, Integrable (fun t => X (t, ω)) ν)
    (hYInt : ∀ ω ∈ good, Integrable (fun t => Y (t, ω)) ν)
    (hSection : ∀ t, μ {ω | Y (t, ω) < X (t, ω)} ≤ ε) :
    μ {ω | (∫ t, Y (t, ω) ∂ν) + slack < ∫ t, X (t, ω) ∂ν} ≤
      ε₀ + ε / ENNReal.ofReal (slack / M) := by
  let bad : Set (T × Ω) := {p | Y p < X p}
  let threshold := ENNReal.ofReal (slack / M)
  let Z (ω : Ω) := ∫⁻ t, bad.indicator 1 (t, ω) ∂ν
  have hBad : MeasurableSet bad := measurableSet_lt hY hX
  have hThreshold : threshold ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (div_pos hSlack hM)
  have hFar := measure_averaged_bad_event_le ν μ bad hBad hThreshold ENNReal.ofReal_ne_top hSection
  have hSubset : {ω | (∫ t, Y (t, ω) ∂ν) + slack < ∫ t, X (t, ω) ∂ν} ⊆
      goodᶜ ∪ {ω | threshold ≤ Z ω} := by
    intro ω hω
    by_cases hg : ω ∈ good
    · apply Set.mem_union_right
      let fiber : Set T := (fun t => (t, ω)) ⁻¹' bad
      let I (t : T) := fiber.indicator (1 : T → ℝ) t
      have hFiber : MeasurableSet fiber := (measurable_id.prodMk measurable_const) hBad
      have hINonneg (t : T) : 0 ≤ I t := indicator_nonneg (fun _ _ => zero_le_one) t
      have hIInt : Integrable I ν := (integrable_const (μ := ν) (1 : ℝ)).indicator hFiber
      have hPoint (t : T) : X (t, ω) ≤ Y (t, ω) + M * I t := by
        by_cases ht : t ∈ fiber
        · rw [show I t = 1 from indicator_of_mem ht _, mul_one]
          exact (hGlobal ω hg t).trans (le_add_of_nonneg_left (hYNonneg t ω))
        · rw [show I t = 0 from indicator_of_notMem ht _, mul_zero, add_zero]
          exact le_of_not_gt ht
      have hIntegral := integral_mono (hXInt ω hg) ((hYInt ω hg).add (hIInt.const_mul M)) hPoint
      simp only [Pi.add_apply] at hIntegral
      rw [integral_add (hYInt ω hg) (hIInt.const_mul M), integral_const_mul] at hIntegral
      have hRatio : slack / M ≤ ∫ t, I t ∂ν := (div_le_iff₀ hM).mpr (by
        change (∫ t, Y (t, ω) ∂ν) + slack < ∫ t, X (t, ω) ∂ν at hω
        nlinarith only [hIntegral, hω])
      have hReal : ENNReal.ofReal (∫ t, I t ∂ν) = Z ω := by
        rw [ofReal_integral_eq_lintegral_ofReal hIInt (Eventually.of_forall hINonneg)]
        apply lintegral_congr
        intro t
        by_cases ht : (t, ω) ∈ bad <;> simp [I, fiber, Set.indicator, ht]
      exact (ENNReal.ofReal_le_ofReal hRatio).trans_eq hReal
    · exact Set.mem_union_left _ hg
  calc
    _ ≤ μ (goodᶜ ∪ {ω | threshold ≤ Z ω}) := measure_mono hSubset
    _ ≤ μ goodᶜ + μ {ω | threshold ≤ Z ω} := measure_union_le _ _
    _ ≤ _ := add_le_add hGood hFar

end LevyProbe
