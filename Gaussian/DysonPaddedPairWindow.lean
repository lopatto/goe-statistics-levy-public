module

public import Gaussian.DysonPaddedBrownianSignal
public import Gaussian.DysonPaddedAdaptiveStart
public import Gaussian.DysonGaussianWindowSelection
public import Gaussian.DysonWindowIndependentPair

/-! Actual Appendix C coupling for two native center ranks on one carrier.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators NNReal

namespace LevyProbe

/-- The common enlarged start with each native center moved to the middle rank. -/
def dysonPaddedPairStart {n : ℕ} (center : Bool → Fin (n+1)) (outer gap : ℝ)
    (d : Bool → Fin (n+1) → ℝ) (α : ℝ) : Fin (2*n+1) → ℝ :=
  let pad (b : Bool) := dysonPaddedStart (center b) (dysonPaddedAdaptiveOuter outer (d b)) gap (d b)
  dysonInterpolateInitial α (pad true) (pad false)

/-- The observation of a Brownian path on the auxiliary carrier of Appendix C. -/
abbrev DysonPaddedBrownianSamples (n : ℕ) := Fin (2*n+1) → brownianDyadicTimes → ℝ

/-- Two native Dyson paths, each with its own original Gaussian matrix law,
and their common enlarged interpolation. Both native rank embeddings see
exactly the corresponding coordinates of the same enlarged Brownian signal. -/
structure DysonPaddedPairWindow {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Q : Measure (DysonPaddedBrownianSamples n)) (T : ℝ≥0)
    (center : Bool → Fin (n+1)) (outer gap : ℝ) (d : Bool → Ω → Fin (n+1) → ℝ) where
  signal : DysonPaddedBrownianSamples n → DysonWindowPath (2*n+1) (dysonPaddedClockRatio n*T:ℝ≥0)
  signal_measurable : Measurable signal
  nativeBrownian : Fin (2*n+1) → ℝ≥0 → DysonPaddedBrownianSamples n → ℝ
  nativeBrownian_law : ∀ i, IsBrownianReal (nativeBrownian i) Q
  nativeBrownian_independent : iIndepFun (fun i p t => nativeBrownian i t p) Q
  native_signal : ∀ᵐ p ∂Q, ∀ (t : Icc (0:ℝ) (T:ℝ)) i,
    dysonPaddedWindowObserve (id : Fin (2*n+1) → Fin (2*n+1)) (signal p) t i =
      Real.sqrt (2/((n+1:ℕ):ℝ))*nativeBrownian i t.val.toNNReal p
  nativePath : Bool → (Ω × DysonPaddedBrownianSamples n) → DysonWindowPath (n+1) T
  native_selection : ∀ b, DysonGaussianWindowSelection (P.prod Q) T (fun p => d b p.1)
    (fun p => dysonPaddedWindowObserve (dysonPaddedRank (center b)) (signal p.2)) (nativePath b)
  paddedPath : Icc (0:ℝ) 1 → (Ω × DysonPaddedBrownianSamples n) →
    DysonWindowPath (2*n+1) (dysonPaddedClockRatio n*T:ℝ≥0)
  padded_selector : ∃ S : (Fin (2*n+1) → ℝ) ×
      DysonWindowPath (2*n+1) (dysonPaddedClockRatio n*T:ℝ≥0) →
        DysonWindowPath (2*n+1) (dysonPaddedClockRatio n*T:ℝ≥0),
    Measurable S ∧ ∀ α p,
      paddedPath α p = S (dysonPaddedPairStart center outer gap (fun b => d b p.1) α.val,signal p.2)
  padded_graph : ∀ᵐ p ∂(P.prod Q), ∀ α : Icc (0:ℝ) 1,
    ((dysonPaddedPairStart center outer gap (fun b => d b p.1) α.val,signal p.2),paddedPath α p) ∈
      dysonWindowSolutionGraph (2*n+1) (NNReal.coe_nonneg _)
  padded_ae_regular : ∀ᵐ p ∂(P.prod Q),
    let a (b : Bool) := dysonPaddedStart (center b) (dysonPaddedAdaptiveOuter outer (d b p.1)) gap (d b p.1)
    LipschitzWith ⟨Real.sqrt (∑ i, (a true i-a false i)^2),Real.sqrt_nonneg _⟩ (fun α => paddedPath α p) ∧
    ∃ γ > 0, ∀ (α : Icc (0:ℝ) 1) (t : Icc (0:ℝ) ((dysonPaddedClockRatio n*T:ℝ≥0):ℝ))
      (i : Fin (2*n)), γ ≤ dysonAdjacentGap (paddedPath α p t) i
  padded_law : ∀ (α : Icc (0:ℝ) 1) (t : Icc (0:ℝ) ((dysonPaddedClockRatio n*T:ℝ≥0):ℝ)),
    let start (p : Ω × DysonPaddedBrownianSamples n) :=
      dysonPaddedPairStart center outer gap (fun b => d b p.1) α.val
    HasLaw (fun p => (start p,paddedPath α p t))
      ((((P.prod Q).map start).prod (goe (2*n+1))).map
        (fun p : (Fin (2*n+1) → ℝ) × UpperEntries (2*n+1) =>
          (p.1,ascendingGOEEigenvalue (diagonalEntries p.1+Real.sqrt t.val • p.2)))) (P.prod Q)

/-- The two-center comparison is realized on the actual product of the
unconditioned joint initial law and a standard enlarged Brownian law. -/
theorem exists_dysonPaddedPairWindow {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (T : ℝ≥0)
    (center : Bool → Fin (n+1)) (outer : ℝ) {gap : ℝ} (hGap : 0 < gap)
    {d : Bool → Ω → Fin (n+1) → ℝ} (hd : ∀ b, AEMeasurable (d b) P)
    (hStrict : ∀ b, ∀ᵐ p ∂P, StrictMono (d b p)) :
    ∃ Q : Measure (DysonPaddedBrownianSamples n), IsProbabilityMeasure Q ∧
      Nonempty (DysonPaddedPairWindow P Q T center outer gap d) := by
  let D := DysonPaddedBrownianSamples n
  let m := 2*n+1
  let U := dysonPaddedClockRatio n*T
  obtain ⟨Q,W,hQ,hW,hWInd⟩ := exists_independent_isBrownianReal (ι:=Fin m)
  let _ := hQ
  let A := P.prod Q
  let f₁ : MeasurePreserving (Prod.fst : Ω × D → Ω) A P := measurePreserving_fst
  let f₂ : MeasurePreserving (Prod.snd : Ω × D → D) A Q := measurePreserving_snd
  obtain ⟨V,C,hV,hVInd,hC,hCEq,hVEq⟩ := exists_dysonPaddedBrownianSignal hW hWInd T
  let nativeSignal (b : Bool) (p : D) : DysonWindowPath (n+1) T :=
    dysonPaddedWindowObserve (dysonPaddedRank (center b)) (C p)
  have hNativeSignal (b : Bool) : Measurable (nativeSignal b) :=
    (dysonPaddedWindowObserve (dysonPaddedRank (center b))).continuous.measurable.comp hC
  have hNative (b : Bool) :
      ∃ X, DysonGaussianWindowSelection A T (fun p : Ω × D => d b p.1)
        (fun p => nativeSignal b p.2) X := by
    let r := dysonPaddedRank (center b)
    let Vb (i : Fin (n+1)) (t : ℝ≥0) (p : Ω × D) := V (r i) t p.2
    have hB (i : Fin (n+1)) : IsBrownianReal (Vb i) A :=
      isBrownianReal_comp_measurePreserving f₂ (hV (r i))
    have hInd : iIndepFun (fun i p t => Vb i t p) A :=
      iIndepFun_brownian_comp_measurePreserving f₂ (fun i => hV (r i)) (hVInd.precomp r.injective)
    have hEq : ∀ᵐ p ∂A, ∀ t : Icc (0:ℝ) (T:ℝ),
        nativeSignal b p.2 t = Real.sqrt (2/((n+1:ℕ):ℝ)) • (fun i => Vb i t.val.toNNReal p) := by
      filter_upwards [f₂.quasiMeasurePreserving.ae hVEq] with p hp
      intro t
      funext i
      exact hp t (r i)
    exact exists_dysonGaussianWindowSelection_of_brownian hB hInd
      ((hNativeSignal b).comp measurable_snd) hEq
      ((hd b).comp_quasiMeasurePreserving f₁.quasiMeasurePreserving)
      (f₁.quasiMeasurePreserving.ae (hStrict b)) (indepFun_prod₀ (hd b) (hNativeSignal b).aemeasurable)
  choose X hX using hNative
  let pad (b : Bool) (p : Ω) : Fin m → ℝ :=
    dysonPaddedStart (center b) (dysonPaddedAdaptiveOuter outer (d b p)) gap (d b p)
  have hPad (b : Bool) : AEMeasurable (pad b) P :=
    (continuous_dysonPaddedAdaptiveStart (center b) outer gap).measurable.comp_aemeasurable (hd b)
  have hPadStrict (b : Bool) : ∀ᵐ p ∂P, StrictMono (pad b p) :=
    (hStrict b).mono fun p hp => strictMono_dysonPaddedAdaptiveStart (center b) outer hGap hp
  have hPadA (b : Bool) : AEMeasurable (fun p : Ω × D => pad b p.1) A :=
    (hPad b).comp_quasiMeasurePreserving f₁.quasiMeasurePreserving
  let W' (t : ℝ≥0) (p : Ω × D) (j : Fin m) := W j t p.2
  have hW'₀ : ∀ᵐ p ∂A, W' 0 p = 0 :=
    f₂.quasiMeasurePreserving.ae (ae_independentBrownian_vector_zero hW)
  have hGrid (t : ℕ → ℝ≥0) (ht : Monotone t) (k : ℕ) :=
    (hasLaw_independentBrownian_vector_increments hW hWInd t ht k).fun_comp f₂.hasLaw
  obtain ⟨R,B,hR,hB,hBInd⟩ := exists_independent_isBrownianReal (ι:=Fin m × Fin m)
  let _ := hR
  obtain ⟨S,hSMeas,hLaw,hS⟩ := exists_dysonWindowInterpolation_of_independent_pair
    (n:=2*n) hB hBInd (W:=W') hW'₀ hGrid (hC.comp measurable_snd)
    (f₂.quasiMeasurePreserving.ae hCEq) (hPadA true) (hPadA false)
    (f₁.quasiMeasurePreserving.ae (hPadStrict true)) (f₁.quasiMeasurePreserving.ae (hPadStrict false))
    (indepFun_prod₀ ((hPad true).prodMk (hPad false)) hC.aemeasurable)
  refine ⟨Q,hQ,⟨⟨C,hC,V,hV,hVInd,hVEq,X,hX,?_,?_,?_,?_,?_⟩⟩⟩
  · exact fun α p => S (dysonPaddedPairStart center outer gap (fun b => d b p.1) α.val,C p.2)
  · exact ⟨S,hSMeas,fun _ _ => rfl⟩
  · exact hS.mono fun p hp => hp.2.1
  · exact hS.mono fun p hp => ⟨hp.1,hp.2.2⟩
  · exact hLaw

end LevyProbe
