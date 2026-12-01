module

public import Gaussian.DysonPaddedMatrixStarts
public import Gaussian.LSYPaddedEndpointMatrixLaw

/-! An exact deterministic elapsed clock on the original Appendix C carrier.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The physical endpoint of an admissible startup uses its prescribed
normalized clock on a single carrier, with the two exact original Gaussian
marginals. The padded matrix observations use zero affine translation. -/
theorem exists_lsy_padded_endpoint_carrier_at_nominal_clock {n : ℕ}
    (x : UpperEntries (n+1)) (center : Bool → Fin (n+1))
    {B ω h τ₀ τ : ℝ} (hτ₀ : 0 < τ₀) (hτ : τ ≤ 1) (hSum : τ₀+h = τ) (hh : 0 < h)
    (hClock : dysonPaddedEnergyScale n*h = ((2*n+1:ℕ):ℝ)^(ω-1)) :
    let N := ((n+1:ℕ):ℝ)
    let C := max (B+3) 5
    let outer := 2*N^(C+200)
    let gap := N^5
    let t : Icc (0:ℝ) ((1:ℝ≥0):ℝ) := ⟨h,hh.le,by change h ≤ 1; linarith only [hτ₀,hτ,hSum]⟩
    let P := (gaussianFrom x τ₀).prod (goe (n+1))
    ∃ (Q : Measure (DysonPaddedBrownianSamples n)), IsProbabilityMeasure Q ∧
    ∃ R : DysonPaddedPairWindow P Q 1 center outer gap dysonPaddedMatrixStarts,
      (DysonPaddedPairWindow.normalizedTime n t).val = ((2*n+1:ℕ):ℝ)^(ω-1) ∧
      HasLaw (fun p => R.nativePath true p t)
        ((gaussianFrom x τ).map ascendingGOEEigenvalue) (P.prod Q) ∧
      HasLaw (fun p => R.nativePath false p t)
        (((goe (n+1)).map ascendingGOEEigenvalue).map (fun d => dysonOUScale h • d)) (P.prod Q) ∧
      ∀ b : Bool,
        let ν := DysonPaddedPairWindow.normalizedEndpointMatrixLaw P Q center outer gap
          dysonPaddedMatrixStarts 0 b t
        IsProbabilityMeasure ν ∧
        HasLaw (fun p => R.normalizedPath 0 (dysonPaddedEndpointLabel b) p
          (DysonPaddedPairWindow.normalizedTime n t)) (ν.map ascendingGOEEigenvalue) (P.prod Q) := by
  intro N C outer gap t P
  have hGap : 0 < gap := by unfold gap N; positivity
  let s : ℝ≥0 := ⟨τ₀,hτ₀.le⟩
  have hs : 0 < s := hτ₀
  obtain ⟨Q,hQ,R,hLaw⟩ := exists_dysonPaddedPairWindow_gaussianFrom_goe x hs 1 center outer hGap
  letI : IsProbabilityMeasure Q := hQ
  obtain ⟨hX,hY⟩ := hLaw t
  change HasLaw (fun p => R.nativePath true p t)
    ((gaussianFrom x (τ₀+h)).map ascendingGOEEigenvalue) (P.prod Q) at hX
  rw [hSum] at hX
  exact ⟨Q,hQ,R,hClock,hX,hY,fun b => R.hasLaw_normalized_fixedEnergy_endpoint 0 b t⟩

end LevyProbe
