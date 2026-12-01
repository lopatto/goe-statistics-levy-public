module

public import Gaussian.LSYPaddedFixedEnergyFactorial

/-! The Appendix C factorial estimate uses the original probability budgets.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe
namespace DysonPaddedPairWindow

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q] {T : ℝ≥0}
  {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}

/-- Combine a retained-rank error bound and the two native support
brackets without changing either marginal law or adding exceptional
events for the padded particles. -/
theorem norm_factorialTest_sub_le_of_padding_failureBounds
    (R : DysonPaddedPairWindow P Q T center outer gap d)
    (shift E E' ρ : ℝ) (hρ : 0 < ρ) (b : Bool) (t : Icc (0:ℝ) (T:ℝ))
    (μ : Measure (UpperEntries (n+1))) [IsFiniteMeasure μ]
    (hNative : HasLaw (fun p => R.nativePath b p t) (μ.map ascendingGOEEigenvalue) (P.prod Q))
    {k : ℕ} {F : (Fin k → ℝ) → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L F)
    {S B ε η p₁ p₂ : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) (hE : |E-E'| ≤ η)
    (hB : ∀ v, ‖F v‖ ≤ B) (hSupport : ∀ v i, S < |v i| → F v = 0)
    (lo hi : Fin (n+1)) :
    let N := ((n+1:ℕ):ℝ)
    let e := N*ρ*(ε+η)
    let ν := normalizedEndpointMatrixLaw P Q center outer gap d shift b t
    let Eₘ := dysonPaddedEnergyScale n*E'+shift
    e ≤ 1 →
    (P.prod Q).real {p | ∃ i, ε <
      |R.paddedEndpoint b p t (dysonPaddedRank (center b) i)-R.nativePath b p t i|} ≤ p₁ →
    (P.prod Q).real {p | ¬(N*ρ*(R.nativePath b p t lo-E) < -S-1 ∧
      S+1 < N*ρ*(R.nativePath b p t hi-E))} ≤ p₂ →
    ‖factorialTest μ E ρ F-factorialTest ν Eₘ ρ F‖ ≤
      ((Finset.Icc lo hi).card:ℝ)^k*((L:ℝ)*e)+
      ((N^k+((2*n+1:ℕ):ℝ)^k)*B)*(p₁+p₂) := by
  intro N e ν Eₘ he hErr hBrackets
  let A := P.prod Q
  let bad₁ : Set (Ω × DysonPaddedBrownianSamples n) :=
    {p | ∃ i, ε < |R.paddedEndpoint b p t (dysonPaddedRank (center b) i)-R.nativePath b p t i|}
  let bad₂ : Set (Ω × DysonPaddedBrownianSamples n) :=
    {p | ¬(N*ρ*(R.nativePath b p t lo-E) < -S-1 ∧ S+1 < N*ρ*(R.nativePath b p t hi-E))}
  let good := (toMeasurable A (bad₁ ∪ bad₂))ᶜ
  have hGood : MeasurableSet good := (measurableSet_toMeasurable _ _).compl
  have hMass : A.real goodᶜ ≤ p₁+p₂ := by
    simp only [good,compl_compl,Measure.real,measure_toMeasurable]
    exact (measureReal_union_le bad₁ bad₂).trans (add_le_add hErr hBrackets)
  have hTrue (p : Ω × DysonPaddedBrownianSamples n) (hp : p ∈ good) : p ∉ bad₁ ∪ bad₂ :=
    fun h => hp (subset_toMeasurable A _ h)
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine (R.norm_factorialTest_sub_le_of_normalized_padding shift E E' ρ hρ b t μ hNative hLip
    hε hη hE hB hSupport lo hi hGood ?_).trans ?_
  · filter_upwards [ae_restrict_mem hGood] with p hp
    have hErr₀ : ∀ i, |R.paddedEndpoint b p t (dysonPaddedRank (center b) i)-R.nativePath b p t i| ≤ ε :=
      fun i => not_lt.mp fun h => hTrue p hp (Or.inl ⟨i,h⟩)
    have hSupport₀ : N*ρ*(R.nativePath b p t lo-E) < -S-1 ∧ S+1 < N*ρ*(R.nativePath b p t hi-E) :=
      of_not_not fun h => hTrue p hp (Or.inr h)
    refine ⟨hErr₀,?_,?_⟩
    · exact hSupport₀.1.trans_le (by linarith only [he])
    · exact (by linarith only [he] : S+e ≤ S+1).trans_lt hSupport₀.2
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hMass (by positivity))

end DysonPaddedPairWindow
end LevyProbe
