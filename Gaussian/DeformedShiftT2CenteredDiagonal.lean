module

public import Gaussian.DeformedShiftCenteredInverseGood
public import Gaussian.DeformedShiftDenominatorStability
import Gaussian.GOEConditioning

/-! The actual centered diagonal resolvent inherits the inverse Schur
weight from the measured denominator event. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- On the native denominator event, the centered diagonal resolvent
has the inverse-square expected denominator weight and a small tail. -/
theorem norm_centered_diagonalResolvent_le_of_schur_event
    {n : ℕ} (u : UpperEntries n) (i : Fin n) (t : ℝ) {z : ℂ} (hz : z.im ≠ 0)
    {d : ℝ} (hd : 0 ≤ d) {S : Set (UpperEntries n)} (hS : MeasurableSet S) :
    let μ := gaussianFrom u t
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let a₀ := ∫ w, A w ∂μ
    |z.im| ≤ ‖a₀‖ → d ≤ ‖a₀‖/2 →
    (∀ w ∈ S, ‖A w-a₀‖ ≤ d) →
    ∀ w ∈ S, ‖diagonalResolvent w i z.re z.im-
      (∫ v, diagonalResolvent v i z.re z.im ∂μ)‖ ≤
      4*d/‖a₀‖^2+(2/|z.im|)*μ.real Sᶜ := by
  intro μ A a₀ ha hda hGood w hw
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hA : Measurable A := ((continuous_resolventEntry i i z.re z.im hz).measurable.inv).neg
  have hInv (v : UpperEntries n) : (A v)⁻¹ = -diagonalResolvent v i z.re z.im :=
    inv_deformedShiftSchurDenominator_eq_neg_diagonalResolvent v i z.re z.im
  have h := norm_inv_sub_integral_inv_le_of_good_event (μ := μ) hA (abs_pos.mpr hz) ha hd hda
    (fun v => abs_height_le_norm_deformedShiftSchurDenominator v i z.re hz) hS hGood w hw
  simp only [hInv,integral_neg] at h
  let G (v : UpperEntries n) := diagonalResolvent v i z.re z.im
  change ‖-G w-(-(∫ v, G v ∂μ))‖ ≤ _ at h
  rw [show -G w-(-(∫ v, G v ∂μ)) = -(G w-(∫ v, G v ∂μ)) by ring,norm_neg] at h
  exact h

end LevyProbe
