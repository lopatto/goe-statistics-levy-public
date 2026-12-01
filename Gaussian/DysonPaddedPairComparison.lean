module

public import Gaussian.DysonPaddedPairWindow
public import Gaussian.DysonPaddedNativeGraph
public import Gaussian.DysonPaddedWindowProbability

/-! Actual simultaneous native-rank comparison at both ends of the padded interpolation.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal

namespace LevyProbe

/-- The two actual endpoint labels of the enlarged interpolation. -/
def dysonPaddedEndpointLabel (b : Bool) : Icc (0:ℝ) 1 :=
  if b then ⟨1,right_mem_Icc.2 zero_le_one⟩ else ⟨0,left_mem_Icc.2 zero_le_one⟩

theorem dysonPaddedPairStart_endpoint {n : ℕ} (center : Bool → Fin (n+1)) (outer gap : ℝ)
    (d : Bool → Fin (n+1) → ℝ) (b : Bool) :
    dysonPaddedPairStart center outer gap d (dysonPaddedEndpointLabel b).val =
      dysonPaddedStart (center b) (dysonPaddedAdaptiveOuter outer (d b)) gap (d b) := by
  cases b <;> simp [dysonPaddedEndpointLabel,dysonPaddedPairStart,
    dysonInterpolateInitial_zero,dysonInterpolateInitial_one]

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q] {T : ℝ≥0}
  {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}

namespace DysonPaddedPairWindow

/-- The enlarged physical path at one of its two native endpoint labels. -/
def paddedEndpoint (R : DysonPaddedPairWindow P Q T center outer gap d) (b : Bool)
    (p : Ω × DysonPaddedBrownianSamples n) : DysonWindowPath (2*n+1) T :=
  dysonPaddedWindowObserve (id : Fin (2*n+1) → Fin (2*n+1))
    (R.paddedPath (dysonPaddedEndpointLabel b) p)

/-- On the actual coupling, a native endpoint stays within the Appendix C
error of its enlarged endpoint on the entire window. Its sole exceptional
contributions are the native position event and the Brownian excited ghosts.
On the same event every ghost stays separated from the original spectral window. -/
theorem measureReal_native_or_ghost_bad_le (R : DysonPaddedPairWindow P Q T center outer gap d)
    (hT : 0 < T) (b : Bool) {radius noise rough : ℝ}
    (hRadius : 1 ≤ radius) (hGap : 2*radius < gap) (hWide : gap ≤ 2*outer) (hNoise : 0 < noise)
    (hSmall : noise+T*(((n:ℝ)/((n+1:ℕ):ℝ))*(gap-2*radius)⁻¹) < radius)
    (hOuter : rough+radius < outer) :
    let A := P.prod Q
    let error := T*(((2*n+1:ℕ):ℝ)/((n+1:ℕ):ℝ))*(outer-(rough+radius))⁻¹
    A.real {p | (∃ t k, error < |R.paddedEndpoint b p t (dysonPaddedRank (center b) k)-R.nativePath b p t k|) ∨
      ∃ t k, |R.paddedEndpoint b p t (dysonPaddedGhostRank (center b) k)| < outer-radius-error} ≤
      A.real {p | ∃ t, rough < ‖R.nativePath b p t‖}+
        2*(n:ℝ)*Real.exp (-(noise^2*((n+1:ℕ):ℝ)/(4*(T:ℝ)))) := by
  intro A error
  let D := DysonPaddedBrownianSamples n
  let N := ((n+1:ℕ):ℝ)
  let hT₀ := NNReal.coe_nonneg T
  let hN : 0 < N := by dsimp [N]; positivity
  let B (p : Ω × D) := dysonPaddedWindowObserve (id : Fin (2*n+1) → Fin (2*n+1)) (R.signal p.2)
  let G (p : Ω × D) := shortRangeRankTimeProjection
    (ContinuousMap.id (Icc (0:ℝ) (T:ℝ))) (dysonPaddedGhostRank (center b)) (B p)
  let z₀ : Icc (0:ℝ) (T:ℝ) := ⟨0,left_mem_Icc.2 hT₀⟩
  let badPos : Set (Ω × D) := {p | ∃ t, rough < ‖R.nativePath b p t‖}
  let badNoise : Set (Ω × D) := {p | ∃ t, noise < ‖G p t-G p z₀‖}
  let bad : Set (Ω × D) := {p | (∃ t k, error <
    |R.paddedEndpoint b p t (dysonPaddedRank (center b) k)-R.nativePath b p t k|) ∨
    ∃ t k, |R.paddedEndpoint b p t (dysonPaddedGhostRank (center b) k)| < outer-radius-error}
  have hIncl : bad ≤ᵐ[A] badPos ∪ badNoise := by
    filter_upwards [(R.native_selection b).graph,R.padded_graph] with p hX hY
    intro hBad
    by_contra hGood
    have hPos (u : Icc (0:ℝ) (T:ℝ)) : ‖R.nativePath b p u‖ ≤ rough :=
      le_of_not_gt fun h => hGood (Or.inl ⟨u,h⟩)
    have hNoi (u : Icc (0:ℝ) (T:ℝ)) : ‖G p u-G p z₀‖ ≤ noise :=
      le_of_not_gt fun h => hGood (Or.inr ⟨u,h⟩)
    have hInitial : R.nativePath b p z₀ = d b p.1 :=
      (extendDysonWindowPath_of_mem hT₀ _ (left_mem_Icc.2 hT₀)).symm.trans hX.1
    have hFixed : dysonPaddedAdaptiveOuter outer (d b p.1) = outer := by
      apply dysonPaddedAdaptiveOuter_eq
      rw [← hInitial]
      linarith only [hPos z₀,hRadius,hOuter]
    have hY' := hY (dysonPaddedEndpointLabel b)
    rw [dysonPaddedPairStart_endpoint,hFixed] at hY'
    have hPhysical := dysonWindowClockMap_solves_native
      (m:=2*n+1) (by omega) hT₀ hN (dysonPaddedStart (center b) outer gap (d b p.1))
      (R.signal p.2) (R.paddedPath (dysonPaddedEndpointLabel b) p) hY'
    have hNative := dysonWindowSolutionGraph_solves_native hT₀ hX
    have hEst := dysonPaddedWindow_native_and_ghost_bounds hT₀ (center b) hN
      (zero_lt_one.trans_le hRadius) hGap hWide hSmall hOuter (d b p.1) (B p)
      hNative.1 hPhysical.1 hNative.2 hPhysical.2 hPos hNoi
    rcases hBad with ⟨t,k,h⟩ | ⟨t,k,h⟩
    · exact (not_lt_of_ge (hEst.1 t k)) h
    · exact (not_lt_of_ge (hEst.2 t k)) h
  let f₂ : MeasurePreserving (Prod.snd : Ω × D → D) A Q := measurePreserving_snd
  let W (k : Fin n) (t : ℝ≥0) (p : Ω × D) := R.nativeBrownian (dysonPaddedGhostRank (center b) k) t p.2
  have hW (k : Fin n) : IsBrownianReal (W k) A :=
    isBrownianReal_comp_measurePreserving f₂ (R.nativeBrownian_law (dysonPaddedGhostRank (center b) k))
  have hG : ∀ᵐ p ∂A, ∀ (t : Icc (0:ℝ) (T:ℝ)) k,
      G p t k = Real.sqrt (2/N)*W k t.val.toNNReal p := by
    filter_upwards [f₂.quasiMeasurePreserving.ae R.native_signal] with p hp
    intro t k
    exact hp t (dysonPaddedGhostRank (center b) k)
  have hTail := measureReal_dysonPaddedGhostNoise_excess_le hT hN hNoise hW hG
  exact (ENNReal.toReal_mono (measure_ne_top A _) (measure_mono_ae hIncl)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hTail))


/-- On the actual coupling, a native endpoint stays within the Appendix C
error of its enlarged endpoint on the entire window. Its sole exceptional
contributions are the native position event and the Brownian excited ghosts. -/
theorem measureReal_sub_native_gt_le (R : DysonPaddedPairWindow P Q T center outer gap d)
    (hT : 0 < T) (b : Bool) {radius noise rough : ℝ}
    (hRadius : 1 ≤ radius) (hGap : 2*radius < gap) (hWide : gap ≤ 2*outer) (hNoise : 0 < noise)
    (hSmall : noise+T*(((n:ℝ)/((n+1:ℕ):ℝ))*(gap-2*radius)⁻¹) < radius)
    (hOuter : rough+radius < outer) :
    let A := P.prod Q
    let error := T*(((2*n+1:ℕ):ℝ)/((n+1:ℕ):ℝ))*(outer-(rough+radius))⁻¹
    A.real {p | ∃ t k, error < |R.paddedEndpoint b p t (dysonPaddedRank (center b) k)-R.nativePath b p t k|} ≤
      A.real {p | ∃ t, rough < ‖R.nativePath b p t‖}+
        2*(n:ℝ)*Real.exp (-(noise^2*((n+1:ℕ):ℝ)/(4*(T:ℝ)))) := by
  intro A error
  exact (measureReal_mono (fun _ h => Or.inl h)).trans
    (R.measureReal_native_or_ghost_bad_le hT b hRadius hGap hWide hNoise hSmall hOuter)

end DysonPaddedPairWindow

end LevyProbe
