module

public import Limiting.AngularStablePolar
public import Limiting.PositiveStableInverseMoment

/-! The normalized positive angular fixed point at zero energy and height. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Real

namespace LevyProbe

/-- The scalar value of the positive angular seed at a unit coordinate. -/
def angularZeroSeedValue (p : ℝ) : ℝ :=
  Real.sqrt (Real.Gamma (1 - p) / (p * Real.Gamma p))

/-- The homogeneous angular seed on the first quadrant. -/
def angularZeroSeed (p : ℝ) (u : ℂ) : ℂ :=
  (angularZeroSeedValue p : ℂ) * (((u.re + u.im) ^ p : ℝ) : ℂ)

theorem angularZeroSeedValue_pos {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    0 < angularZeroSeedValue p :=
  Real.sqrt_pos.2 (div_pos (Real.Gamma_pos_of_pos (by linarith)) (mul_pos hp (Real.Gamma_pos_of_pos hp)))

private theorem angularPairing_ofReal (a : ℝ) (u : ℂ) :
    angularPairing (a : ℂ) u = ((a * (u.re + u.im) : ℝ) : ℂ) := by
  unfold angularPairing
  rw [Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_add, mul_add]

/-- The exact positive fixed point of the angular operator at zero, with no exceptional alpha. -/
theorem angularUpsilonTransform_angularZeroSeed {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) {u : ℂ}
    (hu : 0 ≤ u.re) (hu' : 0 ≤ u.im) (hu₀ : 0 < u.re + u.im) :
    angularUpsilonTransform p 0 (angularZeroSeed p) u = angularZeroSeed p u := by
  let q := angularZeroSeedValue p
  let c := Real.Gamma (1 - p)
  let a := mixtureScale p q
  let μ := positiveStableMeasure p
  let D (x : ℝ) : ℂ := ((a * x : ℝ) : ℂ)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_positiveStableMeasure hp hp₁
  have hq : 0 < q := angularZeroSeedValue_pos hp hp₁
  have ha : 0 < a := mixtureScale_pos hp₁ hq
  have hc : 0 < c := Real.Gamma_pos_of_pos (by linarith)
  have hΓ : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  have haPower : c * a ^ p = q := gamma_mul_mixtureScale_rpow hp hp₁ hq
  have hqPower : q ^ 2 = c / (p * Real.Gamma p) :=
    Real.sq_sqrt (div_nonneg hc.le (mul_nonneg hp.le hΓ.le))
  have hD : Measurable D := by unfold D; fun_prop
  have hX := ae_pos_positiveStableMeasure hp hp₁
  have hRe : ∀ᵐ x ∂μ, 0 < (-Complex.I * (0 : ℂ) + D x).re := by
    filter_upwards [hX] with x hx
    simpa only [zero_mul, mul_zero, zero_add, D, Complex.ofReal_re] using mul_pos ha hx
  have hK : ∀ᵐ x ∂μ, ‖-Complex.I * (0 : ℂ) + D x‖ ≤ 1 * (-Complex.I * (0 : ℂ) + D x).re := by
    filter_upwards [hX] with x hx
    simp only [mul_zero, zero_add, one_mul, D, Complex.ofReal_re, Complex.norm_of_nonneg (mul_nonneg ha.le hx.le),
      le_refl]
  have hMoment := integrable_and_integral_rpow_neg_positiveStableMeasure hp hp₁ hp
  have hInv : Integrable (fun x => (-Complex.I * (0 : ℂ) + D x).re ^ (-p)) μ := by
    refine (hMoment.1.const_mul (a ^ (-p))).congr ?_
    filter_upwards [hX] with x hx
    simp only [mul_zero, zero_add, D, Complex.ofReal_re, Real.mul_rpow ha.le hx.le]
  have hHom (r : ℝ) (hr : 0 < r) (v : ℂ) (hv : 0 < v.re) (hv' : 0 < v.im) :
      angularZeroSeed p ((r : ℂ) * v) = ((r ^ p : ℝ) : ℂ) * angularZeroSeed p v := by
    simp only [angularZeroSeed, Complex.re_ofReal_mul, Complex.im_ofReal_mul, ← mul_add,
      Real.mul_rpow hr.le (add_nonneg hv.le hv'.le), Complex.ofReal_mul]
    ring
  have hLap (v : ℂ) (hv : 0 < v.re) (hv' : 0 < v.im) :
      (∫ x, Complex.exp (-(angularPairing (D x) v)) ∂μ) = Complex.exp (-angularZeroSeed p v) := by
    let b := v.re + v.im
    have hb : 0 ≤ b := add_nonneg hv.le hv'.le
    have hPair (x : ℝ) : angularPairing (D x) v = ((a * b * x : ℝ) : ℂ) := by
      dsimp only [D]
      rw [angularPairing_ofReal]
      unfold b
      norm_cast
      ring
    simp_rw [hPair, ← Complex.ofReal_neg, ← Complex.ofReal_exp, integral_complex_ofReal]
    have hh := integral_exp_neg_mul_positiveStableMeasure hp hp₁ (mul_nonneg ha.le hb)
    change ((∫ x, Real.exp (-(a * b * x)) ∂positiveStableMeasure p : ℝ) : ℂ) = _
    rw [hh, Real.mul_rpow ha.le hb, ← mul_assoc, show Real.Gamma (1 - p) * a ^ p = q from haPower]
    rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
    rfl
  rw [angularUpsilonTransform_eq_integral_inverseAngle hD hp hp₁ zero_le_one 0 hHom hLap hu hu' hu₀ hRe hK hInv]
  let b := u.re + u.im
  have hb : 0 < b := hu₀
  have hE (x : ℝ) (hx : 0 < x) :
      angularPairing (-Complex.I * (0 : ℂ) + D x)⁻¹ u ^ (p : ℂ) =
        (((b ^ p * a ^ (-p) : ℝ)) : ℂ) * ((x ^ (-p) : ℝ) : ℂ) := by
    simp only [mul_zero, zero_add, D, ← Complex.ofReal_inv, angularPairing_ofReal]
    rw [← Complex.ofReal_cpow (mul_nonneg (inv_nonneg.mpr (mul_nonneg ha.le hx.le)) hb.le),
      Real.mul_rpow (inv_nonneg.mpr (mul_nonneg ha.le hx.le)) hb.le, Real.inv_rpow (mul_nonneg ha.le hx.le),
      ← Real.rpow_neg (mul_nonneg ha.le hx.le), Real.mul_rpow ha.le hx.le, ← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    ring
  have hEInt : (∫ x, angularPairing (-Complex.I * (0 : ℂ) + D x)⁻¹ u ^ (p : ℂ) ∂μ) =
      (((b ^ p * a ^ (-p) : ℝ)) : ℂ) * ((∫ x, x ^ (-p) ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    exact integral_congr_ae (hX.mono fun x hx => hE x hx)
  have hMom : (∫ x, x ^ (-p) ∂μ) = c⁻¹ / (p * Real.Gamma p) := by
    change (∫ x, x ^ (-p) ∂positiveStableMeasure p) = _
    rw [hMoment.2, div_self hp.ne', Real.Gamma_one, mul_one, neg_div, div_self hp.ne', Real.rpow_neg_one]
  change (c : ℂ) * (∫ x, angularPairing (-Complex.I * (0 : ℂ) + D x)⁻¹ u ^ (p : ℂ) ∂μ) =
    (q : ℂ) * ((b ^ p : ℝ) : ℂ)
  rw [hEInt, hMom, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [Real.rpow_neg ha.le, show a ^ p = q / c from (eq_div_iff hc.ne').2 (by linarith [haPower])]
  have hqRel : q * (p * Real.Gamma p) * q = c := by
    calc
      _ = q ^ 2 * (p * Real.Gamma p) := by ring
      _ = _ := (eq_div_iff (mul_pos hp hΓ).ne').mp hqPower
  field_simp
  nlinarith

end LevyProbe
