module

public import Gaussian.ShiftHelfferFull

/-! The exact divided-difference evaluation of a product of scalar resolvents. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

private theorem helfferScalarResolvent_mul_eq_dividedDifference
    {a b x y : ℝ} (hab : a ≠ b) (hy : y ≠ 0) :
    helfferScalarResolvent a x y * helfferScalarResolvent b x y =
      (helfferScalarResolvent a x y - helfferScalarResolvent b x y) / Complex.ofReal (b-a) := by
  have hDen (v : ℝ) : (v : ℂ) - (x : ℂ) - (y : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hIm := congrArg Complex.im h
    simp [Complex.mul_im, hy] at hIm
  have hba : (b : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hab.symm
  rw [Complex.ofReal_sub]
  unfold helfferScalarResolvent
  field_simp [hDen a, hDen b, hba]
  ring

/-- Integrating the product of two distinct scalar poles returns the divided
difference of the test. -/
theorem integral_helfferDbarTwice_mul_two_scalarResolvents
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) {a b : ℝ} (hab : a ≠ b) :
    let P (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2 *
      (helfferScalarResolvent a p.1 p.2 * helfferScalarResolvent b p.1 p.2)
    Integrable P ∧ (∫ p, P p) = Complex.ofReal (2 * Real.pi * ((f a - f b) / (b-a))) := by
  intro P
  let U (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2 * helfferScalarResolvent a p.1 p.2
  let V (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2 * helfferScalarResolvent b p.1 p.2
  have hU : Integrable U := integrable_helfferDbarTwice_mul_resolvent hf hχ hfs hχs he hflat a
  have hV : Integrable V := integrable_helfferDbarTwice_mul_resolvent hf hχ hfs hχs he hflat b
  have hP : P = fun p => (U p - V p) / Complex.ofReal (b-a) := by
    funext p
    by_cases hp : p.2 = 0
    · have hd : deriv χ 0 = 0 := deriv_helfferCutoff_eq_zero hflat (by simpa using he)
      simp [P, U, V, helfferDbarTwice, hp, hd]
    · dsimp only [P, U, V]
      rw [helfferScalarResolvent_mul_eq_dividedDifference hab hp]
      simp only [div_eq_mul_inv]
      ring
  refine ⟨?_, ?_⟩
  · rw [hP]
    exact (hU.sub hV).div_const _
  · rw [hP, integral_div, integral_sub hU hV]
    change ((∫ p : ℝ × ℝ, helfferDbarTwice f χ p.1 p.2 * helfferScalarResolvent a p.1 p.2) -
      (∫ p : ℝ × ℝ, helfferDbarTwice f χ p.1 p.2 * helfferScalarResolvent b p.1 p.2)) /
      Complex.ofReal (b-a) = _
    rw [integral_helfferDbarTwice_resolvent hf hχ hfs hχs he hflat heven a,
      integral_helfferDbarTwice_resolvent hf hχ hfs hχs he hflat heven b]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub]
    simp only [div_eq_mul_inv]
    push_cast
    ring

end LevyProbe
