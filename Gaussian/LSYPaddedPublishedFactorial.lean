module

public import Gaussian.LSYPaddedFactorialEvent
public import Gaussian.LSYPaddedFactorialPower

/-! The original Appendix C estimates give a vanishing fixed-energy factorial error. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace LevyProbe

namespace DysonPaddedPairWindow

/-- With the LSY v4 physical error for positions and centers, the
local factorial error loses exactly one power of the original dimension. -/
theorem norm_factorialTest_sub_le_published_padding_power
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q] {T : ℝ≥0}
    {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}
    (R : DysonPaddedPairWindow P Q T center outer gap d)
    (shift E E' ρ : ℝ) (hρ : 0 < ρ) (b : Bool) (t : Icc (0:ℝ) (T:ℝ))
    (μ : Measure (UpperEntries (n+1))) [IsFiniteMeasure μ]
    (hNative : HasLaw (fun p => R.nativePath b p t) (μ.map ascendingGOEEigenvalue) (P.prod Q))
    {k : ℕ} {F : (Fin k → ℝ) → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L F)
    {S B M q D : ℝ} (hM : ρ ≤ M) (hB : ∀ v, ‖F v‖ ≤ B)
    (hSupport : ∀ v i, S < |v i| → F v = 0) (lo hi : Fin (n+1)) :
    let N := ((n+1:ℕ):ℝ)
    let ν := normalizedEndpointMatrixLaw P Q center outer gap d shift b t
    let Eₘ := dysonPaddedEnergyScale n*E'+shift
    2*M*N^(-99:ℝ) ≤ 1 →
    |E-E'| ≤ N^(-100:ℝ) →
    ((Finset.Icc lo hi).card:ℝ) ≤ 3*N^q →
    (P.prod Q).real {p | ∃ i, N^(-100:ℝ) <
      |R.paddedEndpoint b p t (dysonPaddedRank (center b) i)-R.nativePath b p t i|} ≤ N^(-D) →
    (P.prod Q).real {p | ¬(N*ρ*(R.nativePath b p t lo-E) < -S-1 ∧
      S+1 < N*ρ*(R.nativePath b p t hi-E))} ≤ N^(-D) →
    ‖factorialTest μ E ρ F-factorialTest ν Eₘ ρ F‖ ≤
      3^k*(L:ℝ)*(2*M)*N^(q*(k:ℝ)-99)+(1+(2:ℝ)^k)*B*2*N^((k:ℝ)-D) := by
  intro N ν Eₘ hSmall hE hSize hPad hBracket
  let ε := N^(-100:ℝ)
  let e := N*ρ*(ε+ε)
  let p := N^(-D)
  have hN : 0 < N := by unfold N; positivity
  have hε : 0 ≤ ε := Real.rpow_nonneg hN.le _
  have he : 0 ≤ e := by unfold e; positivity
  have hp : 0 ≤ p := Real.rpow_nonneg hN.le _
  have hError : e ≤ 2*M*N^(-99:ℝ) :=
    lsy_padded_microscopic_error_le hρ.le hM hε hε le_rfl le_rfl
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hNorm := R.norm_factorialTest_sub_le_of_padding_failureBounds
    shift E E' ρ hρ b t μ hNative hLip hε hε hE hB hSupport lo hi (hError.trans hSmall) hPad hBracket
  have hProb : p+p ≤ (2:ℝ)*N^(-D) := by unfold p; rw [two_mul]
  have hMajorant := lsy_padded_factorial_error_le_power_majorant (n:=n) (k:=k) (γ:=99)
    (by positivity : 0 ≤ ((Finset.Icc lo hi).card:ℝ)) he (add_nonneg hp hp)
    L.coe_nonneg hB₀ hSize hError hProb
  exact hNorm.trans hMajorant

end DysonPaddedPairWindow

end LevyProbe
