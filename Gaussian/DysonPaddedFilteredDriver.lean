module

public import Gaussian.DysonPaddedNormalizedBrownian
public import Gaussian.DysonBrownianProductFiltration
public import Gaussian.BrownianVectorMeasurableVersions

/-! The actual normalized Appendix C signal has a measurable continuous Brownian filtration.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

namespace LevyProbe
namespace DysonPaddedPairWindow

/-- The common signal on the independent augmented carrier is represented
by a globally measurable, everywhere continuous Brownian family.
All ranks are adapted to the same filtration containing the initial arrays. -/
theorem exists_normalizedFilteredDriver {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Q : Measure (DysonPaddedBrownianSamples n)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {T : ℝ≥0}
    {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}
    (R : DysonPaddedPairWindow P Q T center outer gap d) :
    ∃ W : Fin (2*n+1) → DysonPaddedBrownianSamples n → C(ℝ≥0,ℝ),
      (∀ i, Measurable (W i)) ∧
      (∀ i, IsBrownianReal (fun t ω => W i ω t) Q) ∧
      iIndepFun (fun i ω t => W i ω t) Q ∧
      (∀ᵐ p ∂Q, ∀ (t : Icc (0:ℝ) (normalizedHorizon n T)) i,
        R.normalizedSignal p t i = Real.sqrt (2/((2*n+1:ℕ):ℝ))*W i p t.val.toNNReal) ∧
      ∀ i, IsFilteredPreBrownianReal (dysonBrownianProductFiltration P Q (fun j t ω => W j ω t))
        (fun t (p : Ω × DysonPaddedBrownianSamples n) => W i p.2 t) (P.prod Q) := by
  obtain ⟨B,hB,hInd,hSignal⟩ := R.exists_normalizedBrownian
  obtain ⟨W,hW,hBW,hIW,hEq⟩ := exists_measurable_independentBrownian_versions hB hInd
  refine ⟨W,hW,hBW,hIW,?_,?_⟩
  · filter_upwards [hSignal,hEq] with p hp he t i
    rw [hp t i,he i t.val.toNNReal]
  · exact fun i => isFilteredPreBrownianReal_brownianProductCoordinates hBW hIW
      (fun j t => (ContinuousMap.measurable_eval t).comp (hW j)) i

end DysonPaddedPairWindow
end LevyProbe
