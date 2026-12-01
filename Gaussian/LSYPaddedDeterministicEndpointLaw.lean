module

public import Gaussian.LSYExactPaddedComparisonCarrier

/-! The padded endpoint matrix law depends only on the initial law and exact variance. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace LevyProbe

/-- The exact endpoint law of the scaled, padded Gaussian matrix after
mixing over its native initial law. The variance is in padded units. -/
def lsyPaddedEndpointLaw {n : ℕ} (u : UpperEntries (n+1)) (s σ : ℝ)
    (center : Bool → Fin (n+1)) (outer gap : ℝ) (b : Bool) : Measure (UpperEntries (2*n+1)) :=
  let P := (gaussianFrom u s).prod (goe (n+1))
  let start (p : UpperEntries (n+1) × UpperEntries (n+1)) :=
    dysonPaddedEnergyScale n • dysonPaddedStart (center b)
      (dysonPaddedAdaptiveOuter outer (dysonPaddedMatrixStarts b p)) gap (dysonPaddedMatrixStarts b p)
  ((P.map start).prod (goe (2*n+1))).map
    (fun p : (Fin (2*n+1) → ℝ) × UpperEntries (2*n+1) => diagonalEntries p.1+Real.sqrt σ • p.2)

/-- The original carrier and deterministic Gaussian mixture give the
same enlarged matrix law when observed at the same normalized variance. -/
theorem normalizedEndpointMatrixLaw_eq_lsyPaddedEndpointLaw {n : ℕ}
    (u : UpperEntries (n+1)) (s : ℝ) {T : ℝ≥0}
    (Q : Measure (DysonPaddedBrownianSamples n)) [IsProbabilityMeasure Q]
    (center : Bool → Fin (n+1)) (outer gap : ℝ) (b : Bool) (t : Icc (0:ℝ) (T:ℝ)) :
    DysonPaddedPairWindow.normalizedEndpointMatrixLaw ((gaussianFrom u s).prod (goe (n+1))) Q
      center outer gap dysonPaddedMatrixStarts 0 b t =
      lsyPaddedEndpointLaw u s (DysonPaddedPairWindow.normalizedTime n t).val center outer gap b := by
  let P := (gaussianFrom u s).prod (goe (n+1))
  let start (p : UpperEntries (n+1) × UpperEntries (n+1)) :=
    dysonPaddedEnergyScale n • dysonPaddedStart (center b)
      (dysonPaddedAdaptiveOuter outer (dysonPaddedMatrixStarts b p)) gap (dysonPaddedMatrixStarts b p)
  have hEig := (continuous_ascendingGOEEigenvalues (n+1)).measurable
  have hD : Measurable (dysonPaddedMatrixStarts (n:=n+1) b) := by
    cases b
    · exact hEig.comp measurable_snd
    · exact hEig.comp measurable_fst
  have hS : Measurable start :=
    (((continuous_dysonPaddedAdaptiveStart (center b) outer gap).measurable.comp hD).const_smul (dysonPaddedEnergyScale n))
  unfold DysonPaddedPairWindow.normalizedEndpointMatrixLaw lsyPaddedEndpointLaw
  have hE : DysonPaddedPairWindow.normalizedStart (center:=center) (outer:=outer) (gap:=gap)
      (d:=dysonPaddedMatrixStarts) 0 (dysonPaddedEndpointLabel b) = start ∘ Prod.fst := by
    funext p
    simp only [DysonPaddedPairWindow.normalizedStart,dysonPaddedPairStart_endpoint,Function.comp_apply]
    change start p.1 + (0 : Fin (2*n+1) → ℝ) = start p.1
    exact add_zero _
  have hMap : (P.prod Q).map (start ∘ Prod.fst) = P.map start := by
    rw [← Measure.map_map hS measurable_fst,measurePreserving_fst.map_eq]
  change (((P.prod Q).map _).prod (goe (2*n+1))).map _ = ((P.map start).prod (goe (2*n+1))).map _
  rw [hE,hMap]

end LevyProbe
