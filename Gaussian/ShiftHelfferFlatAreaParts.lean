module

public import Gaussian.ShiftHighHorizontalContour
public import Gaussian.ShiftVeryHighVerticalCutoff

/-! The flat central cutoff and its retained vertical contribution. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set

namespace LevyProbe

/-- On the central rectangle the cutoff is flat, so the horizontal
term is the full almost-analytic weight. -/
theorem integral_shiftHighHorizontal_central_eq_helffer
    {f : ℝ → ℝ} {Z : ℂ → ℂ} {a b ell h R : ℝ} (hR : 0 < R) (hh : h < R) :
    let χ := scaledShiftCutoff R
    let D := Icc a b ×ˢ {y : ℝ | ell ≤ |y| ∧ |y| ≤ h}
    (∫ p in D, shiftHighHorizontalIntegrand f χ Z p) =
      ∫ p in D, helfferDbarTwice f χ p.1 p.2*Z ((p.1:ℂ)+(p.2:ℂ)*Complex.I) := by
  intro χ D
  have hD : MeasurableSet D := measurableSet_Icc.prod ((isClosed_le continuous_const continuous_abs).inter
    (isClosed_le continuous_abs continuous_const)).measurableSet
  apply setIntegral_congr_fun hD
  intro p hp
  have hY : |p.2| < R := (show |p.2| ≤ h from hp.2.2).trans_lt hh
  have hCut : deriv χ p.2 = 0 :=
    (eventuallyEq_one_scaledShiftCutoff hR hY).deriv_eq.trans (deriv_const p.2 1)
  change shiftHighHorizontalIntegrand f χ Z p =
    helfferDbarTwice f χ p.1 p.2*Z ((p.1:ℂ)+(p.2:ℂ)*Complex.I)
  rw [helfferDbarTwice_eq_horizontal_add_vertical]
  simp [shiftHighHorizontalIntegrand,helfferDbarTwiceVertical,hCut]

/-- The vertical cutoff derivative vanishes below the retained lower
height. Its retained area therefore equals its full area. -/
theorem integral_helfferDbarTwiceVertical_retained_eq_full
    {f : ℝ → ℝ} {Z : ℂ → ℂ} {ell R : ℝ} (hR : 0 < R) (hEll : ell ≤ R) :
    let χ := scaledShiftCutoff R
    let V (p : ℝ × ℝ) := helfferDbarTwiceVertical f χ p.1 p.2*Z ((p.1:ℂ)+(p.2:ℂ)*Complex.I)
    (∫ p in {p : ℝ × ℝ | ell ≤ |p.2|},V p) = ∫ p,V p := by
  intro χ V
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  have hp' : ¬ ell ≤ |p.2| := hp
  have hY := (lt_of_not_ge hp').trans_le hEll
  have hCut : deriv χ p.2 = 0 :=
    (eventuallyEq_one_scaledShiftCutoff hR hY).deriv_eq.trans (deriv_const p.2 1)
  simp [V,helfferDbarTwiceVertical,hCut]

end LevyProbe
