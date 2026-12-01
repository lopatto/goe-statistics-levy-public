module

public import Gaussian.DysonPaddedNormalizedBrownian
public import Gaussian.DysonPaddedCentralNormalization
public import Gaussian.AffineSpectralMeasure

/-! The actual padded coupling as a real-time trace family in canonical coordinates. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe
namespace DysonPaddedPairWindow

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {Q : Measure (DysonPaddedBrownianSamples n)} {T : ℝ≥0}
  {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}

/-- The centered compressed initial arrays, with the same deterministic
native energy centers throughout the common interpolation. -/
def normalizedStartPair (e : Bool → ℝ) (b : Bool) (p : Ω × DysonPaddedBrownianSamples n) :
    Fin (2*n+1) → ℝ :=
  dysonPaddedCenteredInput (center b) (dysonPaddedAdaptiveOuter outer (d b p.1)) gap (e b) (d b p.1)

/-- The affine interpolation in real parameter and time needed by the local law. -/
def normalizedTraceTrack (R : DysonPaddedPairWindow P Q T center outer gap d)
    (e : Bool → ℝ) (p : Ω × DysonPaddedBrownianSamples n) (α t : ℝ) : Fin (2*n+1) → ℝ :=
  if h : α ∈ Icc (0:ℝ) 1 then
    extendDysonWindowPath (normalizedHorizon_nonneg n T)
      (R.normalizedPath (-dysonPaddedEnergyScale n*(α*e true+(1-α)*e false)) ⟨α,h⟩ p) t
  else 0

omit [MeasurableSpace Ω] in
theorem normalizedStart_eq_affineSpectralPosition (e : Bool → ℝ)
    (p : Ω × DysonPaddedBrownianSamples n) (α : Icc (0:ℝ) 1) :
    let a := dysonPaddedEnergyScale n
    let x := normalizedStartPair (center:=center) (outer:=outer) (gap:=gap) (d:=d) e false p
    let y := normalizedStartPair (center:=center) (outer:=outer) (gap:=gap) (d:=d) e true p
    normalizedStart (center:=center) (outer:=outer) (gap:=gap) (d:=d)
        (-a*(α.val*e true+(1-α.val)*e false)) α p =
      affineSpectralPosition x (y-x) α.val := by
  intro a x y
  rw [normalizedStart_eq_affineCenteredInputs]
  change dysonInterpolateInitial α.val y x = _
  funext i
  simp only [dysonInterpolateInitial,affineSpectralPosition,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  ring

/-- Each fixed padded label and time retains its exact Gaussian endpoint law. -/
theorem hasLaw_normalizedTraceTrack (R : DysonPaddedPairWindow P Q T center outer gap d)
    (e : Bool → ℝ) {α t : ℝ} (hα : α ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) (normalizedHorizon n T)) :
    let X := normalizedStartPair (center:=center) (outer:=outer) (gap:=gap) (d:=d) e
    let D (p : Ω × DysonPaddedBrownianSamples n) := affineSpectralPosition (X false p) (X true p-X false p) α
    HasLaw (fun p => (D p,R.normalizedTraceTrack e p α t))
      ((((P.prod Q).map D).prod (goe (2*n+1))).map
        (fun p : (Fin (2*n+1) → ℝ) × UpperEntries (2*n+1) =>
          (p.1,ascendingGOEEigenvalue (diagonalEntries p.1+Real.sqrt t • p.2)))) (P.prod Q) := by
  intro X D
  let b := -dysonPaddedEnergyScale n*(α*e true+(1-α)*e false)
  let a : Icc (0:ℝ) 1 := ⟨α,hα⟩
  have hD : normalizedStart (center:=center) (outer:=outer) (gap:=gap) (d:=d) b a = D :=
    funext fun p => normalizedStart_eq_affineSpectralPosition e p a
  have hEq (p : Ω × DysonPaddedBrownianSamples n) :
      R.normalizedTraceTrack e p α t = R.normalizedPath b a p ⟨t,ht⟩ := by
    rw [normalizedTraceTrack,dite_eq_left hα,extendDysonWindowPath_of_mem _ _ ht]
  simpa only [hD,hEq] using R.hasLaw_normalized_endpoint b a ⟨t,ht⟩

/-- The normalized Brownian coordinates lifted to the actual product carrier
drive every label at once, with the correct initial values and full equation. -/
theorem exists_normalizedTraceTrack_commonBrownian
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (R : DysonPaddedPairWindow P Q T center outer gap d) (e : Bool → ℝ) :
    let X := normalizedStartPair (center:=center) (outer:=outer) (gap:=gap) (d:=d) e
    let D (α : ℝ) (p : Ω × DysonPaddedBrownianSamples n) := affineSpectralPosition (X false p) (X true p-X false p) α
    let σ := Real.sqrt (2/((2*n+1:ℕ):ℝ))
    ∃ W : Fin (2*n+1) → ℝ≥0 → Ω × DysonPaddedBrownianSamples n → ℝ,
      (∀ i, IsBrownianReal (W i) (P.prod Q)) ∧
      iIndepFun (fun i p t => W i t p) (P.prod Q) ∧
      ∀ᵐ p ∂(P.prod Q), ∀ α : Icc (0:ℝ) 1, R.normalizedTraceTrack e p α.val 0 = D α.val p ∧
        DysonPathOn (normalizedHorizon n T) (fun t i => σ*W i t.toNNReal p)
          (R.normalizedTraceTrack e p α.val) := by
  intro X D σ
  obtain ⟨W,hW,hInd,hSignal⟩ := R.exists_normalizedBrownian
  let f : Ω × DysonPaddedBrownianSamples n → DysonPaddedBrownianSamples n := Prod.snd
  have hf : MeasurePreserving f (P.prod Q) Q := measurePreserving_snd
  refine ⟨fun i t p => W i t (f p),fun i => isBrownianReal_comp_measurePreserving hf (hW i),
    iIndepFun_brownian_comp_measurePreserving hf hW hInd,?_⟩
  let b (a : Icc (0:ℝ) 1) := -dysonPaddedEnergyScale n*(a.val*e true+(1-a.val)*e false)
  filter_upwards [hf.quasiMeasurePreserving.ae hSignal,R.ae_normalized_graph b] with p hp hGraph a
  have hEq : R.normalizedTraceTrack e p a.val =
      extendDysonWindowPath (normalizedHorizon_nonneg n T) (R.normalizedPath (b a) a p) := by
    funext t
    rw [normalizedTraceTrack,dite_eq_left a.property]
  have hFull := hGraph a
  have hD := normalizedStart_eq_affineSpectralPosition
    (center:=center) (outer:=outer) (gap:=gap) (d:=d) e p a
  rw [hEq]
  change _ = _ ∧ DysonPathOn _ _ _
  refine ⟨hFull.1.trans hD,hFull.2.continuousOn,hFull.2.strictMono,?_⟩
  intro t ht i
  have h := hFull.2.integral_eq t ht i
  change _ = _+extendDysonWindowPath (normalizedHorizon_nonneg n T) (R.normalizedSignal p.2) t i+_ at h
  have hSig : R.normalizedSignal p.2 ⟨t,ht⟩ i = σ*W i t.toNNReal (f p) := hp ⟨t,ht⟩ i
  rw [extendDysonWindowPath_of_mem _ (R.normalizedSignal p.2) ht,hSig] at h
  exact h

end DysonPaddedPairWindow
end LevyProbe
