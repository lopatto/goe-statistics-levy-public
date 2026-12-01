module

public import Gaussian.InterpolationReferenceBorel
public import Gaussian.InterpolationTraceLocalLaw
public import Gaussian.DysonJointEndpointGoodCarrier
import Gaussian.GOEConditioning

/-! Conditional mixed trace estimates on the simultaneous Dyson carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LevyProbe

/-- An exact fixed-start trace estimate transfers to the retained-start
Dyson endpoint, including its dependence on the reference exterior atoms. -/
theorem measure_interpolationReference_traceDeviation_le_of_good_starts
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D Z : Ω → Fin n → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hLaw : HasLaw (fun ω => (D ω,Z ω))
      (((P.map D).prod (goe n)).map (fun p : (Fin n → ℝ) × UpperEntries n =>
        (p.1,ascendingGOEEigenvalue (diagonalEntries p.1+Real.sqrt t • p.2)))) P)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) (J I : Set ℝ) (hη : ∀ η ∈ I, 0 < η) (R : ℝ → ℝ)
    (good : Set Ω) {εStart ε : ℝ≥0∞} (hStart : P goodᶜ ≤ εStart)
    (hTail : ∀ ω ∈ good, gaussianFrom (diagonalEntries (D ω)) t {y | ∃ E ∈ J, ∃ η ∈ I,
      R η < ‖traceResolvent y E η-freeSpectralMeasureStieltjes
        (interpolationReferenceMeasure p lo hi ψ (D ω)) t ((E : ℂ)+(η : ℂ)*Complex.I)‖} ≤ ε) :
    P {ω | ∃ E ∈ J, ∃ η ∈ I, let z := (E : ℂ)+(η : ℂ)*Complex.I
      R η < ‖stieltjesVector (Z ω) z-freeSpectralMeasureStieltjes
        (interpolationReferenceMeasure p lo hi ψ (D ω)) t z‖} ≤ εStart+ε := by
  let A := {v : (Fin n → ℝ) × (Fin n → ℝ) | ∃ E ∈ J, ∃ η ∈ I,
    let z := (E : ℂ)+(η : ℂ)*Complex.I
    R η < ‖stieltjesVector v.2 z-freeSpectralMeasureStieltjes
      (interpolationReferenceMeasure p lo hi ψ v.1) t z‖}
  have hA : MeasurableSet A :=
    (isOpen_interpolationReference_traceDeviationPairs hp₀ hp₁ h hψ ht J I hη R).measurableSet
  change P {ω | (D ω,Z ω) ∈ A} ≤ εStart+ε
  apply measure_dysonEndpointEvent_le_of_carrier_good hLaw hA good hStart
  intro ω hω
  rw [Measure.map_apply (continuous_ascendingGOEEigenvalues n).measurable (measurable_prodMk_left hA)]
  convert hTail ω hω using 2
  ext y
  simp only [A,mem_preimage,mem_ofPred_eq]
  constructor <;> rintro ⟨E,hE,η,hI,hR⟩ <;> refine ⟨E,hE,η,hI,?_⟩
  · rwa [← traceResolvent_eq_stieltjesVector_ascendingGOEEigenvalue y E η] at hR
  · rwa [traceResolvent_eq_stieltjesVector_ascendingGOEEigenvalue y E η] at hR

/-- The same transfer in real probabilities matches the arbitrary-power
probability statements of the local law and the interpolation mesh. -/
theorem measureReal_interpolationReference_traceDeviation_le_of_good_starts
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D Z : Ω → Fin n → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hLaw : HasLaw (fun ω => (D ω,Z ω))
      (((P.map D).prod (goe n)).map (fun p : (Fin n → ℝ) × UpperEntries n =>
        (p.1,ascendingGOEEigenvalue (diagonalEntries p.1+Real.sqrt t • p.2)))) P)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) (J I : Set ℝ) (hη : ∀ η ∈ I, 0 < η) (R : ℝ → ℝ)
    (good : Set Ω) {εStart ε : ℝ} (hε : 0 ≤ ε) (hStart : P.real goodᶜ ≤ εStart)
    (hTail : ∀ ω ∈ good, (gaussianFrom (diagonalEntries (D ω)) t).real {y | ∃ E ∈ J, ∃ η ∈ I,
      R η < ‖traceResolvent y E η-freeSpectralMeasureStieltjes
        (interpolationReferenceMeasure p lo hi ψ (D ω)) t ((E : ℂ)+(η : ℂ)*Complex.I)‖} ≤ ε) :
    P.real {ω | ∃ E ∈ J, ∃ η ∈ I, let z := (E : ℂ)+(η : ℂ)*Complex.I
      R η < ‖stieltjesVector (Z ω) z-freeSpectralMeasureStieltjes
        (interpolationReferenceMeasure p lo hi ψ (D ω)) t z‖} ≤ εStart+ε := by
  have hStart' := ENNReal.ofReal_le_ofReal hStart
  rw [Measure.real,ENNReal.ofReal_toReal (measure_ne_top P _)] at hStart'
  have hTail' (ω : Ω) (hω : ω ∈ good) :
      gaussianFrom (diagonalEntries (D ω)) t {y | ∃ E ∈ J, ∃ η ∈ I,
        R η < ‖traceResolvent y E η-freeSpectralMeasureStieltjes
          (interpolationReferenceMeasure p lo hi ψ (D ω)) t ((E : ℂ)+(η : ℂ)*Complex.I)‖} ≤ ENNReal.ofReal ε := by
    let _ : IsProbabilityMeasure (gaussianFrom (diagonalEntries (D ω)) t) :=
      gaussianFrom_probability (diagonalEntries (D ω)) t
    have h := ENNReal.ofReal_le_ofReal (hTail ω hω)
    rwa [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  have hP := measure_interpolationReference_traceDeviation_le_of_good_starts ht hLaw hp₀ hp₁ h hψ J I hη R
    good hStart' hTail'
  have hS : 0 ≤ εStart := (measureReal_nonneg (μ := P) (s := goodᶜ)).trans hStart
  have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) hP
  simpa only [← ENNReal.ofReal_add hS hε,ENNReal.toReal_ofReal (add_nonneg hS hε),Measure.real] using hR

end LevyProbe
