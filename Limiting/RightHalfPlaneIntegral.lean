module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Bochner integration of holomorphic kernels with uniform right-half-plane bounds. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace LevyProbe

private theorem measurable_rightHalfPlane_deriv {Ω : Type*} [MeasurableSpace Ω]
    (F : ℂ → Ω → ℂ) {z : ℂ} (hz : 0 < z.re)
    (hMeas : ∀ w, 0 < w.re → Measurable (F w))
    (hDiff : ∀ x, DifferentiableAt ℂ (fun w => F w x) z) :
    Measurable (fun x => deriv (fun w => F w x) z) := by
  let s (n : ℕ) : ℂ := ((1 / ((n:ℝ)+1) : ℝ) : ℂ)
  have hPos (n : ℕ) : 0 < (s n).re := by
    simp only [s,Complex.ofReal_re]
    positivity
  have hSeq : Tendsto s atTop (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => ?_⟩
    · simpa only [s,Function.comp_def,Complex.ofReal_zero] using ((Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    · intro hn
      exact (hPos n).ne' (by simpa using congrArg Complex.re hn)
  refine measurable_of_tendsto_metrizable
    (f := fun n x => (s n)⁻¹ • (F (z+s n) x-F z x)) (fun n => ?_) ?_
  · have hm : Measurable (fun x => F (z+s n) x-F z x) :=
      (hMeas (z+s n) (by simp only [Complex.add_re]; linarith [hPos n])).sub (hMeas z hz)
    simp only [smul_eq_mul]
    change Measurable ((fun _ => (s n)⁻¹) * (fun x => F (z+s n) x-F z x))
    exact measurable_const.mul hm
  · exact tendsto_pi_nhds.mpr fun x => (hDiff x).hasDerivAt.tendsto_slope_zero.comp hSeq

/-- The probability average of a holomorphic kernel is holomorphic when
its value and local Lipschitz bounds are uniform in the sample. -/
theorem differentiableOn_rightHalfPlane_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : ℂ → Ω → ℂ)
    (hMeas : ∀ z, 0 < z.re → Measurable (F z))
    (hDiff : ∀ x, DifferentiableOn ℂ (fun z => F z x) {z | 0 < z.re})
    (hControl : ∀ b > 0, ∃ M : ℝ, ∃ K : ℝ≥0, ∀ x,
      (∀ z : ℂ, b ≤ z.re → ‖F z x‖ ≤ M) ∧
      LipschitzOnWith K (fun z => F z x) {z | b ≤ z.re}) :
    DifferentiableOn ℂ (fun z => ∫ x, F z x ∂μ) {z | 0 < z.re} := by
  intro z hz
  have hzPos : 0 < z.re := hz
  let b := z.re/2
  have hb : 0 < b := half_pos hzPos
  have hbz : b < z.re := by dsimp [b]; linarith
  obtain ⟨M,K,hK⟩ := hControl b hb
  have hs : {w : ℂ | b ≤ w.re} ∈ 𝓝 z :=
    mem_of_superset ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hbz)
      (fun _ hw => le_of_lt hw)
  have hD (x : Ω) : DifferentiableAt ℂ (fun w => F w x) z :=
    (hDiff x).differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)
  have hIntegr : Integrable (F z) μ :=
    Integrable.of_bound (hMeas z hz).aestronglyMeasurable M
      (.of_forall fun x => (hK x).1 z hbz.le)
  have hF' := (measurable_rightHalfPlane_deriv F hz hMeas hD).aestronglyMeasurable (μ := μ)
  have hL : ∀ᵐ x ∂μ, LipschitzOnWith (Real.nnabs ((K:ℝ))) (fun w => F w x) {w | b ≤ w.re} :=
    .of_forall fun x => by simpa using (hK x).2
  have hDeriv := (hasDerivAt_integral_of_dominated_loc_of_lip hs
    ((show ∀ᶠ w in 𝓝 z, b ≤ w.re from hs).mono
      fun w hw => (hMeas w (hb.trans_le hw)).aestronglyMeasurable)
    hIntegr hF' hL (integrable_const _) (.of_forall fun x => (hD x).hasDerivAt)).2
  exact hDeriv.differentiableAt.differentiableWithinAt

/-- Uniform bounds and Lipschitz constants survive the probability average. -/
theorem rightHalfPlane_integral_control {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ℂ → Ω → ℂ)
    (hMeas : ∀ z, 0 < z.re → Measurable (F z))
    {b M : ℝ} (hb : 0 < b) {K : ℝ≥0}
    (hControl : ∀ x, (∀ z : ℂ, b ≤ z.re → ‖F z x‖ ≤ M) ∧
      LipschitzOnWith K (fun z => F z x) {z | b ≤ z.re}) :
    (∀ z : ℂ, b ≤ z.re → ‖∫ x, F z x ∂μ‖ ≤ M) ∧
      LipschitzOnWith K (fun z => ∫ x, F z x ∂μ) {z | b ≤ z.re} := by
  have hIntegr (z : ℂ) (hz : b ≤ z.re) : Integrable (F z) μ :=
    Integrable.of_bound (hMeas z (hb.trans_le hz)).aestronglyMeasurable M
      (.of_forall fun x => (hControl x).1 z hz)
  constructor
  · intro z hz
    simpa [measureReal_def] using norm_integral_le_of_norm_le_const (μ := μ)
      (.of_forall fun x => (hControl x).1 z hz)
  · apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    rw [dist_eq_norm,← integral_sub (hIntegr z hz) (hIntegr w hw)]
    simpa [measureReal_def] using norm_integral_le_of_norm_le_const (μ := μ)
      (.of_forall fun x => by simpa only [dist_eq_norm] using (hControl x).2.dist_le_mul z hz w hw)

end LevyProbe
