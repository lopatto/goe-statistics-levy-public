module

public import Gaussian.LSYPaddedEndpointMatrixLaw
public import Gaussian.FactorialTestAscendingLaw
public import Gaussian.FactorialCouplingBand

/-! The original fixed-energy test is stable under the actual Appendix C padding.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe
namespace DysonPaddedPairWindow

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q] {T : ℝ≥0}
  {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}

/-- Transfer the original fixed-energy factorial test through Appendix C.
The only local input is a native bracket of the compact support and the
same retained particle error already used in the path comparison. -/
theorem norm_factorialTest_sub_le_of_normalized_padding
    (R : DysonPaddedPairWindow P Q T center outer gap d)
    (shift E E' ρ : ℝ) (hρ : 0 < ρ) (b : Bool) (t : Icc (0:ℝ) (T:ℝ))
    (μ : Measure (UpperEntries (n+1))) [IsFiniteMeasure μ]
    (hNative : HasLaw (fun p => R.nativePath b p t) (μ.map ascendingGOEEigenvalue) (P.prod Q))
    {k : ℕ} {F : (Fin k → ℝ) → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L F)
    {S B ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) (hE : |E-E'| ≤ η)
    (hB : ∀ v, ‖F v‖ ≤ B) (hSupport : ∀ v i, S < |v i| → F v = 0)
    (lo hi : Fin (n+1)) {good : Set (Ω × DysonPaddedBrownianSamples n)} (hGood : MeasurableSet good) :
    let e := ((n+1:ℕ):ℝ)*ρ*(ε+η)
    let ν := normalizedEndpointMatrixLaw P Q center outer gap d shift b t
    let Eₘ := dysonPaddedEnergyScale n*E'+shift
    (∀ᵐ p ∂((P.prod Q).restrict good),
      (∀ i, |R.paddedEndpoint b p t (dysonPaddedRank (center b) i)-R.nativePath b p t i| ≤ ε) ∧
      ((n+1:ℕ):ℝ)*ρ*(R.nativePath b p t lo-E) < -S-e ∧
      S+e < ((n+1:ℕ):ℝ)*ρ*(R.nativePath b p t hi-E)) →
    ‖factorialTest μ E ρ F-factorialTest ν Eₘ ρ F‖ ≤
      ((Finset.Icc lo hi).card:ℝ)^k*((L:ℝ)*e)+
      ((((n+1:ℕ):ℝ)^k+((2*n+1:ℕ):ℝ)^k)*B)*(P.prod Q).real goodᶜ := by
  intro e ν Eₘ hLocal
  let ι := (dysonPaddedRank (center b)).toEmbedding
  let t' := normalizedTime n t
  let a := dysonPaddedEndpointLabel b
  let x (p : Ω × DysonPaddedBrownianSamples n) (i : Fin (n+1)) :=
    ((n+1:ℕ):ℝ)*ρ*(R.nativePath b p t i-E)
  let y (p : Ω × DysonPaddedBrownianSamples n) (i : Fin (2*n+1)) :=
    ((2*n+1:ℕ):ℝ)*ρ*(R.normalizedPath shift a p t' i-Eₘ)
  obtain ⟨hν,hPadded⟩ := R.hasLaw_normalized_fixedEnergy_endpoint shift b t
  let _ : IsProbabilityMeasure ν := hν
  have he : 0 ≤ e := by unfold e; positivity
  apply norm_factorialTest_sub_le_of_embedded_ascending_coupling hNative hPadded E Eₘ ρ ρ ι
    hLip he hB hSupport (Finset.Icc lo hi) hGood
  have hGraph₁ := ((R.native_selection b).graph).filter_mono (ae_mono (Measure.restrict_le_self (s := good)))
  have hGraph₂ := (R.ae_normalized_graph (fun _ => shift)).filter_mono (ae_mono (Measure.restrict_le_self (s := good)))
  filter_upwards [hLocal,hGraph₁,hGraph₂] with p hp hX hY
  have hX := (dysonWindowSolutionGraph_solves_native (NNReal.coe_nonneg T) hX).2 t
  have hY := (dysonWindowSolutionGraph_solves_native (normalizedHorizon_nonneg n T) (hY a)).2 t'
  have hx : Monotone (x p) := fun i j hij =>
    mul_le_mul_of_nonneg_left (sub_le_sub_right (hX.monotone hij) E) (by positivity)
  have hy : Monotone (y p) := fun i j hij =>
    mul_le_mul_of_nonneg_left (sub_le_sub_right (hY.monotone hij) Eₘ) (by positivity)
  have hι (i : Fin (n+1)) : ι i = dysonPaddedRank (center b) i := rfl
  have hPoint (i : Fin (n+1)) : |y p (ι i)-x p i| ≤ e := by
    simpa only [y,x,hι,a,t',Eₘ,e,abs_of_pos hρ] using
      R.abs_normalized_fixedEnergy_sub_native_le shift E E' ρ b p t i (hp.1 i) hE
  have hLeft : y p (ι lo) < -S := by
    linarith only [hp.2.1,(abs_le.mp (hPoint lo)).2]
  have hRight : S < y p (ι hi) := by
    linarith only [hp.2.2,(abs_le.mp (hPoint hi)).1]
  refine ⟨outside_dysonPaddedRank_of_boundary (center b) lo hi hy hLeft hRight,?_,?_⟩
  · intro i hiSite
    exact (outside_ordered_factorialBand_of_boundary_coupling
      (hy.comp (dysonPaddedRank (center b)).monotone) hx he hp.2.1 hp.2.2
      (hPoint lo) (hPoint hi) i hiSite).symm
  · intro i _
    rw [abs_sub_comm]
    exact hPoint i

end DysonPaddedPairWindow
end LevyProbe
