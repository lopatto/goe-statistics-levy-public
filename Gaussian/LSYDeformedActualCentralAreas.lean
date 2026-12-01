module

public import Gaussian.LSYDeformedNativeRaisedAreas
public import Gaussian.DeformedShiftT2JointHolomorphy
public import Gaussian.DeformedShiftT2KernelReflection

/-! The two central error areas of the actual deformed flow. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal

namespace LevyProbe

/-- The central native trace and deletion error powers apply to the
actual deformed Gaussian flow at the common raised cutoff. -/
theorem exists_eventually_lsy_deformed_native_raised_areas
    {δ ω₁ ωℓ κ σ A : ℝ} (hδ : 0 < δ) (hω : 0 < ω₁) (hκ : 0 ≤ κ)
    (hJump : ω₁ < ωℓ) (hGap : ω₁+κ < 9*ω₁/5) (hω₃ : 9*ω₁/5 < 1)
    (hσ : 0 ≤ σ) (hReserve : 5*δ+σ < ω₁/10) (hA : 1 < A)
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
      0 < ε ∧ ε ≤ (time:ℝ) ∧ (time:ℝ) ≤ t ∧ t ≤ h ∧
      ∀ (u : UpperEntries n) (r P : ℝ), 0 < r → r ≤ 1 → 1 ≤ P →
        RegularAt u 0 r low 10 A → t ≤ N^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ s : ℝ, |s| ≤ N^σ →
          let R := N^P
          let f := deformedShiftGrowingRawHeatProfileTest time density cutoff rInner R
          let χ := scaledShiftCutoff R
          let a := -(r/4)
          let b := r/4
          let D := Icc a b ×ˢ {y : ℝ | ε ≤ |y| ∧ |y| ≤ h}
          let F₁ := deformedShiftT1SolvedResidual u t f s
          let F₂ := deformedShiftT2DeletionKernel u t f s
          ‖∫ p in D, helfferDbarTwice f χ p.1 p.2*F₁ ((p.1:ℂ)+(p.2:ℂ)*Complex.I)‖ ≤ N^(-c) ∧
          ‖(Complex.I*(s:ℂ)/(2*(Real.pi:ℂ)))*deformedShiftVarianceContourAreaPair f f χ D D F₂‖ ≤ N^(-c) :=
  exists_eventually_lsy_deformed_native_raised_areas_of_joint
    hδ hω hκ hJump hGap hω₃ hσ hReserve hA hρ
    (fun _ u _ ht hu _ hf s => differentiableOn_deformedShiftT2DeletionKernel u hu ht hf s)
    (fun _ u t _ _ f _ s z v _ hv => deformedShiftT2DeletionKernel_conj u t f s (z := z) (q := v) hv)

end LevyProbe
