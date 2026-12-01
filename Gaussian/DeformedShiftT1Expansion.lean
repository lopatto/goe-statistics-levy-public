module

public import Gaussian.DeformedShiftDenominatorBounds
public import Gaussian.DeformedShiftReciprocalExpansion
import Comparison.ResolventHeight

/-! Exact tilted first term of the deformed characteristic-function equation. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- The actual diagonal resolvent satisfies the centered second-order expansion
with integrable quadratic and cubic terms at every positive spectral height. -/
theorem ae_centered_diagonalResolvent_eq_schur_expansion
    {n : ℕ} (u : UpperEntries n) (i : Fin n) (t E : ℝ) {η : ℝ} (hη : 0 < η) :
    let μ := gaussianFrom u t
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i E η
    let a := ∫ w, A w ∂μ
    let G (w : UpperEntries n) := diagonalResolvent w i E η
    let D (w : UpperEntries n) := A w-a
    let R (w : UpperEntries n) := D w^3/(a^3*A w)
    Integrable (fun w => D w^2) μ ∧ Integrable R μ ∧
      ∀ᵐ w ∂μ, G w-(∫ v, G v ∂μ) = D w/a^2 -
        (D w^2-(∫ v, D v^2 ∂μ))/a^3 + (R w-(∫ v, R v ∂μ)) := by
  intro μ A a G D R
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have hInv (w : UpperEntries n) : -(A w)⁻¹ = G w := by
    rw [show (A w)⁻¹ = -G w from inv_deformedShiftSchurDenominator_eq_neg_diagonalResolvent w i E η,
      neg_neg]
  have hG : Integrable G μ := (integrable_const η⁻¹).mono'
    (continuous_resolventEntry i i E η hη.ne').measurable.aestronglyMeasurable
    (ae_of_all _ fun w => norm_resolventEntry_le_inv_height w i i E hη)
  have hA (w : UpperEntries n) : A w ≠ 0 := by
    intro h
    have hIm := le_im_deformedShiftSchurDenominator w i E hη
    change η ≤ (A w).im at hIm
    rw [h,Complex.zero_im] at hIm
    exact hη.not_ge hIm
  have ha : a ≠ 0 := by
    intro h
    have hIm := le_im_integral_deformedShiftSchurDenominator u i t E hη
    change η ≤ a.im at hIm
    rw [h,Complex.zero_im] at hIm
    exact hη.not_ge hIm
  have h := ae_centered_neg_inv_eq_third_order (A := A) (memLp_deformedShiftSchurDenominator u i t E hη)
    (by simpa only [hInv] using hG) (ae_of_all _ hA) ha
  simpa only [hInv] using h

/-- Against a bounded minor-measurable phase, the first Taylor term of the
centered diagonal resolvent is exactly the centered cavity trace. -/
theorem integral_mul_centered_diagonalResolvent_eq_schur_expansion
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (E : ℝ) {η : ℝ} (hη : 0 < η)
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : ∀ w, ‖T w‖ ≤ C) :
    let μ := gaussianFrom u t
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i E η
    let a := ∫ w, A w ∂μ
    let G (w : UpperEntries n) := diagonalResolvent w i E η
    let m (w : UpperEntries n) := normalizedMinorResolventTrace w i E η
    let D (w : UpperEntries n) := A w-a
    let R (w : UpperEntries n) := D w^3/(a^3*A w)
    let W (w : UpperEntries n) := T (zeroSites w {i})
    (∫ w, W w*(G w-(∫ v, G v ∂μ)) ∂μ) =
      ((t : ℂ)/a^2)*(∫ w, W w*(m w-(∫ v, m v ∂μ)) ∂μ) -
        (∫ w, W w*(D w^2-(∫ v, D v^2 ∂μ)) ∂μ)/a^3 +
        ∫ w, W w*(R w-(∫ v, R v ∂μ)) ∂μ := by
  intro μ A a G m D R W
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  obtain ⟨hD₂,hR,hExp⟩ := ae_centered_diagonalResolvent_eq_schur_expansion u i t E hη
  have hAI := (memLp_deformedShiftSchurDenominator u i t E hη).integrable (by norm_num)
  have hD : Integrable D μ := hAI.sub (integrable_const _)
  have hW : Measurable W := hT.comp (measurable_zeroSites {i})
  have hWC : ∀ w, ‖W w‖ ≤ C := fun w => hC _
  let B₁ (w : UpperEntries n) := W w*D w
  let B₂ (w : UpperEntries n) := W w*(D w^2-(∫ v, D v^2 ∂μ))
  let B₃ (w : UpperEntries n) := W w*(R w-(∫ v, R v ∂μ))
  have hB₁ : Integrable B₁ μ := hD.bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWC)
  have hB₂ : Integrable B₂ μ := (hD₂.sub (integrable_const _)).bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWC)
  have hB₃ : Integrable B₃ μ := (hR.sub (integrable_const _)).bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWC)
  have hAB : (fun w => W w*(G w-(∫ v, G v ∂μ))) =ᵐ[μ]
      (fun w => B₁ w/a^2) - (fun w => B₂ w/a^3) + B₃ := by
    filter_upwards [hExp] with w hw
    change G w-(∫ v, G v ∂μ) = D w/a^2 -
      (D w^2-(∫ v, D v^2 ∂μ))/a^3 + (R w-(∫ v, R v ∂μ)) at hw
    simp only [hw, B₁,B₂,B₃,Pi.sub_apply,Pi.add_apply]
    ring
  have hMinor : (∫ w, B₁ w ∂μ) = (t : ℂ)*(∫ w, W w*(m w-(∫ v, m v ∂μ)) ∂μ) :=
    integral_mul_centered_deformedShiftSchurDenominator_eq_minor u hu i ht E hη T hT hC
  rw [integral_congr_ae hAB, integral_add' ((hB₁.div_const _).sub (hB₂.div_const _)) hB₃,
    integral_sub' (hB₁.div_const _) (hB₂.div_const _), integral_div, integral_div, hMinor]
  dsimp only [B₂,B₃]
  ring

end LevyProbe
