module

public import Gaussian.LSYPaddedShiftIndependence
public import Gaussian.DysonWindowGOEEndpoint

/-! Both original comparisons use the same retained native GOE reference law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The joint ordered GOE start and its exact native additive endpoint. -/
def dysonReferenceGOEEndpointLaw (n : ℕ) (t : ℝ) :
    Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  ((((goe n).map ascendingGOEEigenvalue).prod (goe n)).map
    (fun p : (Fin n → ℝ) × UpperEntries n =>
      (p.1,ascendingGOEEigenvalue (diagonalEntries p.1+Real.sqrt t • p.2))))

namespace DysonPaddedPairWindow

/-- The right native reference retains the initial GOE spectrum. Its joint
law is the same for every first start and every independent Brownian carrier. -/
theorem hasLaw_nativeReferenceGOEEndpoint {n : ℕ}
    {L : Measure (UpperEntries (n+1))} [IsProbabilityMeasure L]
    {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q]
    {T : ℝ≥0} {center : Bool → Fin (n+1)} {outer gap : ℝ}
    (R : DysonPaddedPairWindow (L.prod (goe (n+1))) Q T center outer gap dysonPaddedMatrixStarts)
    (t : Icc (0:ℝ) (T:ℝ)) :
    HasLaw (fun p => (ascendingGOEEigenvalue p.1.2,R.nativePath false p t))
      (dysonReferenceGOEEndpointLaw (n+1) t.val) ((L.prod (goe (n+1))).prod Q) := by
  let P := L.prod (goe (n+1))
  let μ := P.prod Q
  have hp : MeasurePreserving (Prod.fst : (UpperEntries (n+1) × UpperEntries (n+1)) ×
      DysonPaddedBrownianSamples n → UpperEntries (n+1) × UpperEntries (n+1)) μ P := measurePreserving_fst
  have hy : MeasurePreserving (Prod.snd : UpperEntries (n+1) × UpperEntries (n+1) → UpperEntries (n+1))
      P (goe (n+1)) := measurePreserving_snd
  have hStart : μ.map (fun p => ascendingGOEEigenvalue p.1.2) = (goe (n+1)).map ascendingGOEEigenvalue :=
    ((hasLaw_map (continuous_ascendingGOEEigenvalues (n+1)).measurable.aemeasurable).comp
      (hy.comp hp).hasLaw).map_eq
  have h := (R.native_selection false).endpoint t
  change HasLaw (fun p => (ascendingGOEEigenvalue p.1.2,R.nativePath false p t))
    (((μ.map (fun p => ascendingGOEEigenvalue p.1.2)).prod (goe (n+1))).map _) μ at h
  rwa [hStart] at h

/-- Applying a shift statistic to the retained start preserves the exact joint
reference endpoint law across the original and auxiliary comparisons. -/
theorem hasLaw_nativeReferenceGOEShiftEndpoint {n : ℕ}
    {L : Measure (UpperEntries (n+1))} [IsProbabilityMeasure L]
    {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q]
    {T : ℝ≥0} {center : Bool → Fin (n+1)} {outer gap : ℝ}
    (R : DysonPaddedPairWindow (L.prod (goe (n+1))) Q T center outer gap dysonPaddedMatrixStarts)
    {ζ : (Fin (n+1) → ℝ) → ℝ} (hζ : Measurable ζ) (t : Icc (0:ℝ) (T:ℝ)) :
    HasLaw (fun p => (ζ (ascendingGOEEigenvalue p.1.2),R.nativePath false p t))
      ((dysonReferenceGOEEndpointLaw (n+1) t.val).map (fun v => (ζ v.1,v.2)))
      ((L.prod (goe (n+1))).prod Q) :=
  (hasLaw_map ((hζ.comp measurable_fst).prodMk measurable_snd).aemeasurable).comp
    (R.hasLaw_nativeReferenceGOEEndpoint t)

/-- In the auxiliary comparison both native starts are GOE. The first
endpoint has the same joint law as the reference endpoint. -/
theorem hasLaw_nativeAuxiliaryGOEEndpoint {n : ℕ}
    {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q]
    {T : ℝ≥0} {center : Bool → Fin (n+1)} {outer gap : ℝ}
    (R : DysonPaddedPairWindow ((goe (n+1)).prod (goe (n+1))) Q T center outer gap dysonPaddedMatrixStarts)
    (t : Icc (0:ℝ) (T:ℝ)) :
    HasLaw (fun p => (ascendingGOEEigenvalue p.1.1,R.nativePath true p t))
      (dysonReferenceGOEEndpointLaw (n+1) t.val) (((goe (n+1)).prod (goe (n+1))).prod Q) := by
  let P := (goe (n+1)).prod (goe (n+1))
  let μ := P.prod Q
  have hp : MeasurePreserving (Prod.fst : (UpperEntries (n+1) × UpperEntries (n+1)) ×
      DysonPaddedBrownianSamples n → UpperEntries (n+1) × UpperEntries (n+1)) μ P := measurePreserving_fst
  have hz : MeasurePreserving (Prod.fst : UpperEntries (n+1) × UpperEntries (n+1) → UpperEntries (n+1))
      P (goe (n+1)) := measurePreserving_fst
  have hStart : μ.map (fun p => ascendingGOEEigenvalue p.1.1) = (goe (n+1)).map ascendingGOEEigenvalue :=
    ((hasLaw_map (continuous_ascendingGOEEigenvalues (n+1)).measurable.aemeasurable).comp
      (hz.comp hp).hasLaw).map_eq
  have h := (R.native_selection true).endpoint t
  change HasLaw (fun p => (ascendingGOEEigenvalue p.1.1,R.nativePath true p t))
    (((μ.map (fun p => ascendingGOEEigenvalue p.1.1)).prod (goe (n+1))).map _) μ at h
  rwa [hStart] at h

end DysonPaddedPairWindow

/-- Two independent original GOE matrices and independent fresh Brownian
motion generate the actual auxiliary comparison with the common padded signal. -/
theorem exists_dysonPaddedAuxiliaryGOEPairWindow (n : ℕ) (T : ℝ≥0)
    (center : Bool → Fin (n+1)) (outer : ℝ) {gap : ℝ} (hGap : 0 < gap) :
    ∃ Q : Measure (DysonPaddedBrownianSamples n), ∃ _hQ : IsProbabilityMeasure Q,
      Nonempty (DysonPaddedPairWindow ((goe (n+1)).prod (goe (n+1))) Q T center outer gap dysonPaddedMatrixStarts) := by
  let μ := goe (n+1)
  let P := μ.prod μ
  have h₁ : MeasurePreserving (Prod.fst : UpperEntries (n+1) × UpperEntries (n+1) → UpperEntries (n+1)) P μ :=
    measurePreserving_fst
  have h₂ : MeasurePreserving (Prod.snd : UpperEntries (n+1) × UpperEntries (n+1) → UpperEntries (n+1)) P μ :=
    measurePreserving_snd
  have hEig := (continuous_ascendingGOEEigenvalues (n+1)).measurable
  have hStrict := goe_ae_strictMono_ascendingGOEEigenvalue (n+1)
  have hMeas (b : Bool) : AEMeasurable (dysonPaddedMatrixStarts (n:=n+1) b) P := by
    cases b
    · exact (hEig.comp h₂.measurable).aemeasurable
    · exact (hEig.comp h₁.measurable).aemeasurable
  have hStarts (b : Bool) : ∀ᵐ p ∂P, StrictMono (dysonPaddedMatrixStarts (n:=n+1) b p) := by
    cases b
    · exact h₂.quasiMeasurePreserving.ae hStrict
    · exact h₁.quasiMeasurePreserving.ae hStrict
  obtain ⟨Q,hQ,hR⟩ := exists_dysonPaddedPairWindow T center outer hGap hMeas hStarts
  exact ⟨Q,hQ,hR⟩

end LevyProbe
