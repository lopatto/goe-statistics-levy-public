module

public import Gaussian.LSYDeformedConditionalClock
public import Gaussian.LSYDeformedConditionalRegularity
public import Gaussian.DeformedShiftGaussianSemigroup
public import Gaussian.DeformedShiftMixtureCharacteristic
public import Gaussian.DeformedShiftCharacteristicDiagonalize
public import Gaussian.ResolventConjugation

/-! The actual deformed input inherits the uniform conditional damping. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory

namespace LevyProbe

/-- LSY (7.18)--(7.20). The original deterministic start is split into an
earlier Gaussian ensemble and a fresh final increment. The earlier
matrix is regular outside the explicit inverse-power exceptional
probability, and diagonalizing it preserves the actual statistic's law. -/
theorem exists_eventually_lsy_deformedConditional_damping
    {d δ τ ω₀ ω₃ A D : ℝ} (hδ : 0 < δ) (hδd : δ < d) (hδ₄ : δ < 1/4)
    (hτ : 0 < τ) (hGap : ω₃ < ω₀) (hA : 1 < A) (hD : 0 ≤ D) :
    ∃ B > 1, ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let t₃ := N^(ω₃-1)
      ∀ (u : UpperEntries n) (G g s : ℝ), 0 < G → G ≤ 1 → N^(d-1) ≤ g →
        N^d*g ≤ s → s ≤ N^(-d)*G^2 → τ*N^(ω₀-1) ≤ s →
        RegularAt u 0 G g 10 A → (∀ i j, i ≠ j → symmetricFill u i j = 0) →
        ∀ (f : ℝ → ℝ), Measurable f → ∀ (ξ a : ℝ), 0 ≤ a →
          (∀ (x : UpperEntries n), RegularAt x 0 (G/2) (N^(4*δ-1)) 10 B →
            (∀ i j, i ≠ j → symmetricFill x i j = 0) →
            ‖charFun ((gaussianFrom x t₃).map (shiftSpectralStatistic f)) ξ‖ ≤ a) →
          ‖charFun ((gaussianFrom u s).map (shiftSpectralStatistic f)) ξ‖ ≤ a+N^(-D) := by
  obtain ⟨B,hB,hReg⟩ := exists_eventually_lsy_deformedConditionalRegularity hδ hδ₄ hA hD
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_lsy_deformedConditionalClock hδ hδd hτ hGap,hReg] with n hClock hRegular
  intro N t₃ u G g s hG hG₁ hg hsLo hsHi hsClock hu hDiag f hf ξ a ha hDamp
  let early := s-t₃
  obtain ⟨ht₃,_,_,hearly,hg',hScale,hearlyLo,hearlyHi⟩ := hClock G g s hG hG₁ hg hsLo hsHi hsClock
  obtain ⟨good,hGood,hTail,hLocal⟩ := hRegular u G g early hG hG₁ hg' hScale hu hearlyLo hearlyHi hDiag
  have hRestart := gaussianMixture_gaussianFrom_time_add u hearly.le ht₃.le
  rw [show early+t₃=s by unfold early; ring] at hRestart
  rw [← hRestart]
  let _ : IsProbabilityMeasure (gaussianFrom u early) := gaussianFrom_probability u early
  refine (norm_charFun_gaussianMixture_map_le_of_good
    (measurable_shiftSpectralStatistic hf) t₃ ξ hGood.measurableSet ha ?_).trans
    (add_le_add le_rfl hTail)
  intro x hx
  rw [← map_shiftSpectralStatistic_gaussianFrom_diagonalEigenvalues x t₃ hf]
  apply hDamp (diagonalEntries (eigenvalue x)) (regularAt_diagonalEigenvalues (hLocal x hx))
  intro i j hij
  rw [symmetricFill_diagonalEntries,Matrix.diagonal_apply_ne _ hij]

end LevyProbe
