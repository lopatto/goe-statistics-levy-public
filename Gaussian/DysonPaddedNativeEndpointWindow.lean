module

public import Gaussian.DysonPaddedMatrixStarts
public import Gaussian.BrownianMeasurePreserving

/-! Native laws and path equations on an already selected padded carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal Interval

namespace LevyProbe
namespace DysonPaddedPairWindow

/-- The native coordinate Brownian motions on the duration of the actual
padded comparison, including the full native sample law. -/
theorem nativePath_brownian_graph {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure (DysonPaddedBrownianSamples n)}
    [IsProbabilityMeasure Q] {T : ℝ≥0} {center : Bool → Fin (n+1)} {outer gap : ℝ}
    {d : Bool → Ω → Fin (n+1) → ℝ} (R : DysonPaddedPairWindow P Q T center outer gap d) (b : Bool) :
    let W (i : Fin (n+1)) (t : ℝ≥0) (p : Ω × DysonPaddedBrownianSamples n) :=
      R.nativeBrownian (dysonPaddedRank (center b) i) t p.2
    let x (p : Ω × DysonPaddedBrownianSamples n) := extendDysonWindowPath T.coe_nonneg (R.nativePath b p)
    (∀ i, IsBrownianReal (W i) (P.prod Q)) ∧
    ∀ᵐ p ∂(P.prod Q), DysonPathOn (T:ℝ)
      (fun t i => Real.sqrt (2/((n+1:ℕ):ℝ))*W i t.toNNReal p) (x p) := by
  intro W x
  let E := DysonPaddedBrownianSamples n
  let f₂ : MeasurePreserving (Prod.snd : Ω × E → E) (P.prod Q) Q := measurePreserving_snd
  let r := dysonPaddedRank (center b)
  let C (p : Ω × E) := dysonPaddedWindowObserve r (R.signal p.2)
  refine ⟨fun i => isBrownianReal_comp_measurePreserving f₂ (R.nativeBrownian_law (r i)),?_⟩
  filter_upwards [(R.native_selection b).graph,f₂.quasiMeasurePreserving.ae R.native_signal] with p hp hSig
  have hG : DysonPathOn T (extendDysonWindowPath T.coe_nonneg (C p)) (x p) := hp.2
  refine ⟨hG.continuousOn,hG.strictMono,?_⟩
  intro t ht i
  have h := hG.integral_eq t ht i
  rw [extendDysonWindowPath_of_mem T.coe_nonneg (C p) ht] at h
  exact h.trans (congrArg (fun z : ℝ => x p 0 i+z+
    ∫ v in (0:ℝ)..t, dysonRepulsion (x p v) i) (hSig ⟨t,ht⟩ (r i)))

/-- Both native endpoint laws hold on any already selected padded comparison
with the original deformed and GOE starts. -/
theorem hasLaw_native_matrixEndpoints {n : ℕ} (u : UpperEntries (n+1)) (s : ℝ≥0)
    {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q] {T : ℝ≥0}
    {center : Bool → Fin (n+1)} {outer gap : ℝ} :
    let P := (gaussianFrom u (s:ℝ)).prod (goe (n+1))
    ∀ (R : DysonPaddedPairWindow P Q T center outer gap dysonPaddedMatrixStarts)
      (t : Icc (0:ℝ) (T:ℝ)),
    HasLaw (fun p => R.nativePath true p t)
      ((gaussianFrom u ((s:ℝ)+t.val)).map ascendingGOEEigenvalue) (P.prod Q) ∧
    HasLaw (fun p => R.nativePath false p t)
      (((goe (n+1)).map ascendingGOEEigenvalue).map (fun d => dysonOUScale t.val • d)) (P.prod Q) := by
  intro P R t
  let L := gaussianFrom u (s:ℝ)
  let G := goe (n+1)
  let Ω := UpperEntries (n+1) × UpperEntries (n+1)
  let E := DysonPaddedBrownianSamples n
  let d (b : Bool) := dysonPaddedMatrixStarts (n:=n+1) b
  let f₁ : MeasurePreserving (Prod.fst : Ω → UpperEntries (n+1)) P L := measurePreserving_fst
  let f₂ : MeasurePreserving (Prod.snd : Ω → UpperEntries (n+1)) P G := measurePreserving_snd
  let M := P.prod Q
  let fr : MeasurePreserving (Prod.fst : Ω × E → Ω) M P := measurePreserving_fst
  have hEig := (continuous_ascendingGOEEigenvalues (n+1)).measurable
  have hM₁ : M.map (fun p : Ω × E => d true p.1) = L.map ascendingGOEEigenvalue :=
    (((hasLaw_map hEig.aemeasurable).comp f₁.hasLaw).comp fr.hasLaw).map_eq
  have hM₂ : M.map (fun p : Ω × E => d false p.1) = G.map ascendingGOEEigenvalue :=
    (((hasLaw_map hEig.aemeasurable).comp f₂.hasLaw).comp fr.hasLaw).map_eq
  have h₁ := (R.native_selection true).hasLaw_matrix_endpoint L hM₁ t
  have h₂ := (R.native_selection false).hasLaw_matrix_endpoint G hM₂ t
  have hT := gaussianMixture_gaussianFrom_eq u s t.val.toNNReal
  rw [NNReal.coe_add,Real.coe_toNNReal _ t.property.1] at hT
  rw [hT] at h₁
  rw [gaussianMixture_goe_ascending_eq_scaled (n+1) t.property.1] at h₂
  exact ⟨h₁,h₂⟩

end DysonPaddedPairWindow
end LevyProbe
