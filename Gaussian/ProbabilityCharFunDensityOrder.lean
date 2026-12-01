module

public import Gaussian.ProbabilityCharFunDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Pointwise comparison and mass normalization for continuous probability densities. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- `universalityperturbation2`: domination of measures with continuous
densities gives their pointwise comparison. -/
theorem continuous_le_of_withDensity_le {p q : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q) (hqNonneg : ∀ x, 0 ≤ q x)
    (h : (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (p x)) ≤
      volume.withDensity (fun x => ENNReal.ofReal (q x))) (x : ℝ) : p x ≤ q x := by
  have hAEraw : (fun x => ENNReal.ofReal (p x)) ≤ᵐ[(volume : Measure ℝ)]
      (fun x => ENNReal.ofReal (q x)) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (ENNReal.measurable_ofReal.comp hp.measurable) (fun s hs _ => ?_)
    rw [← withDensity_apply _ hs, ← withDensity_apply _ hs]
    exact h s
  have hAE : ∀ᵐ y : ℝ ∂volume, p y ≤ q y := by
    filter_upwards [hAEraw] with y hy
    exact (ENNReal.ofReal_le_ofReal_iff (hqNonneg y)).mp hy
  have hDense : Dense {y | p y ≤ q y} := (volume : Measure ℝ).dense_of_ae hAE
  have hClosed : IsClosed {y | p y ≤ q y} := isClosed_le hp hq
  change x ∈ {y | p y ≤ q y}
  rw [hClosed.closure_eq.symm, hDense.closure_eq]
  exact mem_univ _

/-- `universalityperturbation2`: the inverse characteristic transform of
a probability measure has unit mass when its characteristic function is integrable. -/
theorem probabilityCharFunDensity_mass {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (charFun μ)) :
    Integrable (probabilityCharFunDensity μ) ∧
      (∫ x, probabilityCharFunDensity μ x) = 1 := by
  obtain ⟨hNonneg, hMeasure⟩ := probabilityCharFunDensity_spec hμ
  have hMass : (∫⁻ x, ENNReal.ofReal (probabilityCharFunDensity μ x)) = 1 := by
    have hEval := congrArg (fun ν : Measure ℝ => ν univ) hMeasure
    simpa only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using hEval.symm
  have hMeas : AEStronglyMeasurable (probabilityCharFunDensity μ) volume :=
    (continuous_probabilityCharFunDensity hμ).aestronglyMeasurable
  have hAE := ae_of_all (volume : Measure ℝ) hNonneg
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hMeas hAE).mp ?_, ?_⟩
  · simp [hMass]
  · rw [integral_eq_lintegral_of_nonneg_ae hAE hMeas, hMass, ENNReal.toReal_one]

end LevyProbe
