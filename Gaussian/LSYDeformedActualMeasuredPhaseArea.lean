module

public import Gaussian.LSYDeformedActualPhaseArea
public import Gaussian.DeformedShiftT2PhaseAreaReflection

/-! The actual native phase error with its frequency reflection. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal

namespace LevyProbe

/-- Both signed halves of the actual phase substitution error obey the
native raised-area power bound. -/
theorem exists_eventually_lsy_deformed_actual_phase_area
    {δ ω₁ ωℓ κ σ A : ℝ} (hδ : 0 < δ) (hω : 0 < ω₁) (hκ : 0 ≤ κ)
    (hJump : ω₁ < ωℓ) (hGap : ω₁+κ < 9*ω₁/5) (hω₃ : 9*ω₁/5 < 1)
    (hσ : 0 ≤ σ) (hσδ : σ ≤ δ) (hReserve : 5*δ+σ < ω₁/10) (hA : 1 < A)
    {density : ℝ≥0} (hρ : 0 < density) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let M := ((2*n-1:ℕ):ℝ)
      let compression := N/M
      let time := Real.toNNReal (M^(ω₁-1)/compression)
      let cutoff := Real.toNNReal (M^ωℓ/(N*(density:ℝ)))
      let rInner := M^(ω₁+κ-1)/compression
      let t := N^(9*ω₁/5-1)
      let low := N^(4*δ-1)
      let ε := N^(5*δ-1)
      let h := 1/(32*A^2)
      ∀ (u : UpperEntries n) (r P : ℝ), 0 < r → r ≤ 1 → 1 ≤ P →
        RegularAt u 0 r low 10 A → t ≤ N^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ s : ℝ, |s| ≤ N^σ →
          let R := N^P
          let f := deformedShiftGrowingRawHeatProfileTest time density cutoff rInner R
          let χ := scaledShiftCutoff R
          let D := Icc (-(r/4)) (r/4) ×ˢ {y : ℝ | ε ≤ |y| ∧ |y| ≤ h}
          let F (z : ℂ) := deformedShiftT2PhaseCovarianceComplex (gaussianFrom u t) f s z/
            (1-deformedShiftExpectedSchurResponse u t z)-deformedShiftT2SolvedFullArea u t f χ s z
          ‖∫ p in D, helfferDbarTwice f χ p.1 p.2*F ((p.1:ℂ)+(p.2:ℂ)*Complex.I)‖ ≤ N^(-c) :=
  exists_eventually_lsy_deformed_actual_phase_area_of_reflection
    hδ hω hκ hJump hGap hω₃ hσ hσδ hReserve hA hρ
    (fun _ u _ ht hu _ _ hf hχ hfS hχS _ he hFlat hEven s z hz => by
      simpa only [deformedShiftT2PhaseRemainder] using
        deformedShiftT2PhaseRemainder_conj u hu ht s hf hχ hfS hχS he hFlat hEven (z:=z) hz)

end LevyProbe
