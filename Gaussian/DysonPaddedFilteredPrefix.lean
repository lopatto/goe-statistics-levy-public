module

public import Gaussian.DysonPaddedFilteredDriver
public import Gaussian.DysonPaddedNormalizedPrefix
public import Gaussian.DysonBrownianPastDecode

/-! Exact causal prefixes and the augmented-filtration version of the padded paths. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe
namespace DysonPaddedPairWindow

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {T : ℝ≥0} {center : Bool → Fin (n+1)} {outer gap : ℝ}
  {d : Bool → Ω → Fin (n+1) → ℝ}

/-- At every deterministic date, the entire normalized solution prefix
is a measurable function of the independent initial data and the full
original Brownian past. The measurable path is adapted to its augmentation. -/
theorem exists_normalizedPrefix_brownianPastFactor
    (R : DysonPaddedPairWindow P Q T center outer gap d) (hd : ∀ b, Measurable (d b))
    {W : Fin (2*n+1) → DysonPaddedBrownianSamples n → C(ℝ≥0,ℝ)}
    (hSignal : ∀ᵐ p ∂Q, ∀ (t : Icc (0:ℝ) (normalizedHorizon n T)) i,
      R.normalizedSignal p t i = Real.sqrt (2/((2*n+1:ℕ):ℝ))*W i p t.val.toNNReal)
    (b : ℝ) (α : Icc (0:ℝ) 1) {s : ℝ≥0} (hs : (s:ℝ) ≤ normalizedHorizon n T) :
    let B := fun i t ω => W i ω t
    let observation p := restrictDysonWindowPath hs (R.normalizedPath b α p)
    ∃ F : (Fin (2*n+1) → Iic s → ℝ) × Ω → DysonWindowPath (2*n+1) s,
      Measurable F ∧ observation =ᵐ[P.prod Q] F ∘ dysonBrownianProductPast B s ∧
      Measurable[dysonBrownianProductFiltration P Q B s] observation := by
  intro B observation
  let σ := Real.sqrt (2/((2*n+1:ℕ):ℝ))
  obtain ⟨U,hU,hDecode⟩ := exists_decode_brownianVectorPast (n:=2*n+1) s σ
  obtain ⟨V,hV,hVeq⟩ := R.exists_normalizedPrefix_pastFactor (fun _ => b)
    (NNReal.coe_nonneg s) hs
  let X (w : Ω) := dysonPaddedEnergyScale n • dysonPaddedPairStart center outer gap (fun k => d k w) α.val +
    (fun _ => b)
  have hX : Measurable X := by
    let pad (k : Bool) (w : Ω) := dysonPaddedStart (center k)
      (dysonPaddedAdaptiveOuter outer (d k w)) gap (d k w)
    have hPad (k : Bool) : Measurable (pad k) :=
      (continuous_dysonPaddedAdaptiveStart (center k) outer gap).measurable.comp (hd k)
    have hInt := (continuous_dysonInterpolateInitial α.val).measurable.comp
      ((hPad true).prodMk (hPad false))
    have hScale : Measurable (fun _ : Ω => dysonPaddedEnergyScale n) := measurable_const
    exact (hScale.smul hInt).add measurable_const
  let F (p : (Fin (2*n+1) → Iic s → ℝ) × Ω) := V (X p.2,U p.1)
  have hF : Measurable F := hV.comp ((hX.comp measurable_snd).prodMk (hU.comp measurable_fst))
  have hPref : Measurable observation := by
    have hPath := R.measurable_normalizedPath_joint hd
      (b:=fun _ => b) measurable_const
    exact (measurable_restrictDysonWindowPath hs).comp
      (hPath.comp (measurable_const.prodMk measurable_id))
  have hf : MeasurePreserving (Prod.snd : Ω × DysonPaddedBrownianSamples n → DysonPaddedBrownianSamples n)
      (P.prod Q) Q := measurePreserving_snd
  have hEq : observation =ᵐ[P.prod Q] F ∘ dysonBrownianProductPast B s := by
    filter_upwards [hVeq,hf.quasiMeasurePreserving.ae hSignal] with p hp hB
    have hD : U (brownianVectorPast B s p.2) =
        restrictDysonWindowPath hs (R.normalizedSignal p.2) :=
      hDecode _ _ (fun t i => hB ⟨t.val,t.property.1,t.property.2.trans hs⟩ i)
    change observation p = V (X p.1,U (brownianVectorPast B s p.2))
    rw [hD]
    exact hp α
  exact ⟨F,hF,hEq,measurable_dysonBrownianProductFiltration_of_pastFactor hPref hF hEq⟩

end DysonPaddedPairWindow
end LevyProbe
