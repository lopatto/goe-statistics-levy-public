module

public import Gaussian.DysonPaddedNormalizedGapSplice

/-! Exact fixed-energy microscopic coordinates on the Appendix C clock.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped NNReal

namespace LevyProbe
namespace DysonPaddedPairWindow

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Q : Measure (DysonPaddedBrownianSamples n)} {T : ℝ≥0}
  {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}

/-- Transport the originally fixed energy along the affine padding chart.
The microscopic scale then agrees identically, including the translation. -/
theorem normalized_fixedEnergy_eq_physical (R : DysonPaddedPairWindow P Q T center outer gap d)
    (shift E ρ : ℝ) (b : Bool) (p : Ω × DysonPaddedBrownianSamples n)
    (t : Icc (0:ℝ) (T:ℝ)) (i : Fin (2*n+1)) :
    ((2*n+1:ℕ):ℝ)*ρ*
      (R.normalizedPath shift (dysonPaddedEndpointLabel b) p (normalizedTime n t) i-
        (dysonPaddedEnergyScale n*E+shift)) =
      ((n+1:ℕ):ℝ)*ρ*(R.paddedEndpoint b p t i-E) := by
  rw [R.normalizedPath_apply_originalTime,add_sub_add_right_eq_sub]
  exact dysonPadded_dilatedGap n ρ (R.paddedEndpoint b p t i) E

/-- If the normalized padded comparison uses a perturbed physical center,
the difference is exactly a constant microscopic translation, independent
of the rank and of the auxiliary affine location. -/
theorem normalized_fixedEnergy_sub_native
    (R : DysonPaddedPairWindow P Q T center outer gap d)
    (shift E E' ρ : ℝ) (b : Bool) (p : Ω × DysonPaddedBrownianSamples n)
    (t : Icc (0:ℝ) (T:ℝ)) (i : Fin (n+1)) :
    ((2*n+1:ℕ):ℝ)*ρ*
      (R.normalizedPath shift (dysonPaddedEndpointLabel b) p (normalizedTime n t) (dysonPaddedRank (center b) i)-
        (dysonPaddedEnergyScale n*E'+shift))-
      ((n+1:ℕ):ℝ)*ρ*(R.nativePath b p t i-E) =
      ((n+1:ℕ):ℝ)*ρ*
        (R.paddedEndpoint b p t (dysonPaddedRank (center b) i)-R.nativePath b p t i+(E-E')) := by
  rw [R.normalized_fixedEnergy_eq_physical]
  ring

/-- Simultaneous position and classical-center errors transfer directly to
the unfolded microscopic position with the original physical dimension. -/
theorem abs_normalized_fixedEnergy_sub_native_le
    (R : DysonPaddedPairWindow P Q T center outer gap d)
    (shift E E' ρ : ℝ) (b : Bool) (p : Ω × DysonPaddedBrownianSamples n)
    (t : Icc (0:ℝ) (T:ℝ)) (i : Fin (n+1)) {e e' : ℝ}
    (hPosition : |R.paddedEndpoint b p t (dysonPaddedRank (center b) i)-R.nativePath b p t i| ≤ e)
    (hEnergy : |E-E'| ≤ e') :
    |((2*n+1:ℕ):ℝ)*ρ*
      (R.normalizedPath shift (dysonPaddedEndpointLabel b) p (normalizedTime n t) (dysonPaddedRank (center b) i)-
        (dysonPaddedEnergyScale n*E'+shift))-
      ((n+1:ℕ):ℝ)*ρ*(R.nativePath b p t i-E)| ≤
      ((n+1:ℕ):ℝ)* |ρ| * (e+e') := by
  rw [R.normalized_fixedEnergy_sub_native,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hPosition hEnergy)) (by positivity)

end DysonPaddedPairWindow
end LevyProbe
