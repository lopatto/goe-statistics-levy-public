module

public import Gaussian.LSYPaddedNativeFactorialCoupling
public import Gaussian.FactorialCouplingObservedBandExpectation

/-! A measured observed-band comparison for the actual native paths. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace LevyProbe
namespace DysonPaddedPairWindow

/-- The exact native deformed factorial expectation and the translated
native GOE sum on its original observed band are compared on one
measurable common event of the padded carrier. -/
theorem norm_factorialTest_sub_integral_native_shift_band_le_of_padded_good
    {n radius k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure (DysonPaddedBrownianSamples n)}
    [IsProbabilityMeasure Q] {T : ℝ≥0} {center : Bool → Fin (n+1)}
    {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}
    (R : DysonPaddedPairWindow P Q T center outer gap d)
    (t : Icc (0:ℝ) (T:ℝ)) {μ : Measure (UpperEntries (n+1))} [IsFiniteMeasure μ]
    (hX : HasLaw (fun p => R.nativePath true p t) (μ.map ascendingGOEEigenvalue) (P.prod Q))
    (lo hi : Bool → Fin (n+1)) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (energy : Bool → ℝ) (observed : (Ω × DysonPaddedBrownianSamples n) → Bool → ℝ)
    (positionError centerError : Bool → ℝ≥0)
    (parabolicShift : (Ω × DysonPaddedBrownianSamples n) → Fin (2*n+1) → ℝ)
    (nativeShift : (Ω × DysonPaddedBrownianSamples n) → ℝ) (hShift : AEMeasurable nativeShift (P.prod Q))
    (BShift : ℝ) (eFlow eShift : ℝ≥0) {F : (Fin k → ℝ) → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L F)
    {S B : ℝ} (hB : ∀ v, ‖F v‖ ≤ B) (hSupport : ∀ v i, S < |v i| → F v = 0)
    (hLo : ∀ b, (lo b:ℝ) = (center b:ℝ)-(radius:ℝ))
    (hHi : ∀ b, (hi b:ℝ) = (center b:ℝ)+(radius:ℝ))
    {good : Set (Ω × DysonPaddedBrownianSamples n)} (hGood : MeasurableSet good) :
    let N := ((n+1:ℕ):ℝ)
    let M := ((2*n+1:ℕ):ℝ)
    let κ := dysonPaddedEnergyScale n
    let sites := shortRangeIndexBlock (dysonPaddedMiddle n) radius
    let native (b : Bool) (p : Ω × DysonPaddedBrownianSamples n) := R.nativePath b p t
    let padded (b : Bool) (p : Ω × DysonPaddedBrownianSamples n) :=
      R.normalizedTraceTrack (fun _ => 0) p (dysonPaddedEndpointLabel b).val (normalizedTime n t).val
    let err := M*ρ*(eFlow:ℝ)+(eShift:ℝ)+N*ρ*((positionError true:ℝ)+(positionError false:ℝ))+
      M*ρ*((centerError true:ℝ)+(centerError false:ℝ))
    (∀ᵐ p ∂(P.prod Q).restrict good,
      |nativeShift p| ≤ BShift ∧
      (∀ b, N*ρ*(native b p (lo b)-energy b)+BShift < -S ∧ S < N*ρ*(native b p (hi b)-energy b)-BShift) ∧
      (∀ b i, (dysonPaddedRank (center b)) i ∈ sites →
        |R.paddedEndpoint b p t (dysonPaddedRank (center b) i)-native b p i| ≤ (positionError b:ℝ)) ∧
      (∀ b, |observed p b-κ*energy b| ≤ (centerError b:ℝ)) ∧
      (∀ j ∈ sites,
        |(padded true p j-observed p true)-(padded false p j-observed p false)-parabolicShift p j| ≤ eFlow) ∧
      (∀ j ∈ sites, |M*ρ*parabolicShift p j-nativeShift p| ≤ eShift)) →
    let band := Finset.Icc (lo false) (hi false)
    ‖factorialTest μ (energy true) ρ F-
      (∫ p, ∑ j ∈ orderedFactorialBand k band,
        F (fun i => N*ρ*(native false p (j i)-energy false)+nativeShift p) ∂(P.prod Q))‖ ≤
      (band.card:ℝ)^k*((L:ℝ)*err)+2*N^k*B*(P.prod Q).real goodᶜ := by
  intro N M κ sites native padded err hPath band
  have hY : AEMeasurable (native false) (P.prod Q) :=
    (continuous_eval_const t).measurable.comp_aemeasurable (R.native_selection false).aemeasurable
  have hMono (b : Bool) : ∀ᵐ p ∂(P.prod Q).restrict good, Monotone (native b p) :=
    ae_restrict_of_ae ((R.native_selection b).graph.mono fun p hp => by
      have h := hp.2.strictMono t.val t.property
      rw [extendDysonWindowPath_of_mem T.coe_nonneg (R.nativePath b p) t.property] at h
      exact h.monotone)
  have hCard : sites.card = band.card := by
    unfold sites band
    rw [← map_Icc_dysonPaddedRank_eq_shortRangeIndexBlock (center false) (lo false) (hi false) (hLo false) (hHi false),
      Finset.card_map]
  have hErr : 0 ≤ err := by unfold err N M; positivity
  apply norm_factorialTest_sub_integral_native_shift_band_le_of_good hX hY (energy true) (energy false)
    ρ hShift band hLip.continuous hB (by positivity) hSupport hGood
  filter_upwards [hPath,hMono true,hMono false] with p hp hx hy
  obtain ⟨hShiftSize,hBrackets,hPosition,hCenter,hFlow,hShiftErr⟩ := hp
  have hOrder (b : Bool) : Monotone (native b p) := by cases b <;> assumption
  refine ⟨?_,?_⟩
  · intro i hOutside
    exact abs_unfolded_shifted_coordinate_gt_of_outside_rank_interval hy (lo false) (hi false)
      (mul_nonneg (Nat.cast_nonneg _) hρ) hShiftSize (hBrackets false).1 (hBrackets false).2 i hOutside
  · have hPair := R.norm_native_factorialSum_sub_shifted_le_of_padded p t lo hi ρ hρ energy (observed p)
      positionError centerError (parabolicShift p) (nativeShift p) BShift eFlow eShift
      hLip hSupport hLo hHi hShiftSize hOrder hBrackets hPosition hCenter hFlow hShiftErr
    rw [hCard] at hPair
    exact hPair

end DysonPaddedPairWindow
end LevyProbe
