module

public import Gaussian.DysonPaddedFilteredPrefix

/-! The normalized Brownian input itself has measurable compact prefixes on the actual padded carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- Any measurable function of the independent original starting sample
is available at every deterministic date in the rank filtration. -/
theorem measurable_start_dysonBrownianProductFiltration {Ω Ω' ι A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace A]
    {P : Measure Ω} {Q : Measure Ω'} {B : ι → ℝ≥0 → Ω' → ℝ}
    (r : ℝ≥0) {f : Ω → A} (hf : Measurable f) :
    Measurable[dysonBrownianProductFiltration P Q B r] (fun w : Ω × Ω' => f w.1) :=
  measurable_dysonBrownianProductFiltration_of_pastFactor
    (hf.comp measurable_fst) (hf.comp measurable_snd) (.rfl)

namespace DysonPaddedPairWindow

/-- The true compressed common signal is determined by the raw normalized
rank Brownian values up to the given date, even if these are observed
through a measurable version of the Brownian coordinates. -/
theorem exists_normalizedSignalPrefix_brownianPastFactor
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {T : ℝ≥0} {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}
    (R : DysonPaddedPairWindow P Q T center outer gap d)
    {W : Fin (2*n+1) → DysonPaddedBrownianSamples n → C(ℝ≥0,ℝ)}
    (hSignal : ∀ᵐ p ∂Q, ∀ (t : Icc (0:ℝ) (normalizedHorizon n T)) i,
      R.normalizedSignal p t i = Real.sqrt (2/((2*n+1:ℕ):ℝ))*W i p t.val.toNNReal)
    {s : ℝ≥0} (hs : (s:ℝ) ≤ normalizedHorizon n T) :
    let B := fun i t ω => W i ω t
    let C (p : Ω × DysonPaddedBrownianSamples n) := restrictDysonWindowPath hs (R.normalizedSignal p.2)
    ∃ F : (Fin (2*n+1) → Iic s → ℝ) → DysonWindowPath (2*n+1) s,
      Measurable F ∧ C =ᵐ[P.prod Q] F ∘ brownianVectorPast B s ∘ Prod.snd ∧
      Measurable[dysonBrownianProductFiltration P Q B s] C := by
  intro B C
  let σ := Real.sqrt (2/((2*n+1:ℕ):ℝ))
  obtain ⟨F,hF,hDecode⟩ := exists_decode_brownianVectorPast (n:=2*n+1) s σ
  have hf : MeasurePreserving (Prod.snd : Ω × DysonPaddedBrownianSamples n → DysonPaddedBrownianSamples n)
      (P.prod Q) Q := measurePreserving_snd
  have hEq : C =ᵐ[P.prod Q] F ∘ brownianVectorPast B s ∘ Prod.snd := by
    filter_upwards [hf.quasiMeasurePreserving.ae hSignal] with p hp
    exact (hDecode _ _ (fun t i => hp ⟨t.val,t.property.1,t.property.2.trans hs⟩ i)).symm
  have hC : Measurable C := (measurable_restrictDysonWindowPath hs).comp
    (R.measurable_normalizedSignal.comp measurable_snd)
  exact ⟨F,hF,hEq,measurable_dysonBrownianProductFiltration_of_pastFactor hC
    (hF.comp measurable_fst) hEq⟩

end DysonPaddedPairWindow
end LevyProbe
