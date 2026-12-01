module

public import Gaussian.DeformedShiftT1CubicRemainder
public import Gaussian.DeformedShiftExceptionalMoments
public import Gaussian.DeformedShiftSchurHigherIntegrability
public import Gaussian.DeformedShiftDenominatorStability
import Gaussian.GOEConditioning

/-! The signed-cubic and fourth/eighth-moment bound for the actual
deformed Schur reciprocal term in (6.59).
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The measured bad event costs the square root of its probability in
the fourth-order remainder of the true signed cubic. -/
theorem norm_integral_deformedShiftT1_cubicRemainder_le_of_measured_floor
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0)
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : 0 ≤ C)
    (hTb : ∀ w, ‖T w‖ ≤ C) {S : Set (UpperEntries n)} (hS : MeasurableSet S)
    {L : ℝ} (hL : 0 < L)
    (hFloor : ∀ w ∈ S, L ≤ ‖deformedShiftSchurDenominator w i z.re z.im‖) :
    let μ := gaussianFrom u t
    let a := |z.im|
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let a₀ := ∫ v, A v ∂μ
    let D (w : UpperEntries n) := A w-a₀
    let W (w : UpperEntries n) := T (zeroSites w {i})
    a₀ ≠ 0 →
    ‖∫ w, W w*(D w^3/(a₀^3*A w)) ∂μ‖ ≤
      (‖∫ w, W w*D w^3 ∂μ‖+(C/L)*(∫ w, ‖D w‖^4 ∂μ)+
        (C/a)*(Real.sqrt (∫ w, ‖D w‖^8 ∂μ)*Real.sqrt (μ.real Sᶜ)))/‖a₀‖^4 := by
  intro μ a A a₀ D W ha₀
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have ha : 0 < a := abs_pos.mpr hz
  have hA : Measurable A := ((continuous_resolventEntry i i z.re z.im hz).measurable.inv).neg
  have hD : Measurable D := hA.sub_const _
  have hW : Measurable W := hT.comp (measurable_zeroSites {i})
  have hDk (k : ℕ) (hk : 0 < k) : Integrable (fun w => ‖D w‖^k) μ :=
    ((memLp_deformedShiftSchurDenominator_nat_of_ne u hu i ht hz hk).sub
      (memLp_const a₀)).integrable_norm_pow'
  have hCubic : Integrable (fun w => W w*D w^3) μ := by
    have hI : Integrable (fun w => D w^3) μ := (hDk 3 (by decide)).mono'
      (hD.pow_const 3).aestronglyMeasurable (ae_of_all _ fun w => (norm_pow (D w) 3).le)
    exact hI.bdd_mul hW.aestronglyMeasurable (ae_of_all _ fun w => hTb _)
  have h₄ := hDk 4 (by decide)
  have h₈ := hDk 8 (by decide)
  have hGood := setIntegral_le_integral (s := S) h₄ (ae_of_all _ fun _ => pow_nonneg (norm_nonneg _) _)
  have hBad := setIntegral_norm_pow_four_le_sqrt_eighth_moment hD h₈ Sᶜ
  have h := norm_integral_centered_schur_cubic_remainder_le hA hW ha₀ hL ha hC
    (fun w => hTb (zeroSites w {i})) (fun w => abs_height_le_norm_deformedShiftSchurDenominator w i z.re hz)
    hS hFloor hCubic h₄
  exact h.trans (div_le_div_of_nonneg_right (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hGood (by positivity)))
    (mul_le_mul_of_nonneg_left hBad (by positivity))) (by positivity))

end LevyProbe
