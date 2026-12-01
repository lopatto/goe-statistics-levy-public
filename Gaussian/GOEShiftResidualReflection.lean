module

public import Gaussian.GOEShiftCovarianceCDFError
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Reflecting the full weighted lower strip to the opposite frequency. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate ContDiff Interval

namespace LevyProbe

/-- The actual complex remainder reflects across the real spectral axis
when the characteristic frequency is reversed. -/
theorem goeShiftCharacteristicComplexResidual_neg_height {n : ℕ}
    {f : ℝ → ℝ} (hf : Measurable f) (s E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    goeShiftCharacteristicComplexResidual n f s ((E : ℂ)+((-η : ℝ) : ℂ)*Complex.I) =
      conj (goeShiftCharacteristicComplexResidual n f (-s) ((E : ℂ)+(η : ℂ)*Complex.I)) := by
  rw [goeShiftCharacteristicComplexResidual_eq_height n hf s E (neg_ne_zero.mpr hη),
    goeShiftCharacteristicComplexResidual_eq_height n hf (-s) E hη,
    shiftResolventCovariance_neg_height]
  simp only [goeSemicircleStieltjes_neg_height, goeSemicircleWeightedStieltjes_neg_height,
    conj_shiftSpectralPhase, map_sub, map_mul, map_div₀, map_add, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, map_neg, charFun_neg,
    Complex.conj_conj, neg_mul, mul_neg, neg_neg, neg_div]

private theorem deriv_even_heightCutoff_neg {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hEven : ∀ y, χ (-y) = χ y) (y : ℝ) :
    deriv χ (-y) = -deriv χ y := by
  have h := ((hχ.differentiable (by norm_num) (-y)).hasDerivAt).comp y
    ((hasDerivAt_id y).neg : HasDerivAt (fun t : ℝ => -t) (-1) y)
  have h₁ : HasDerivAt χ (-deriv χ (-y)) y := by
    convert h using 1
    · funext t
      exact (hEven t).symm
    · ring
  linarith only [h₁.deriv]

/-- An even almost-analytic height cutoff makes the doubled Wirtinger
weight conjugate under height reflection. -/
theorem helfferDbarTwice_neg_height {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hEven : ∀ y, χ (-y) = χ y) (f : ℝ → ℝ) (x y : ℝ) :
    helfferDbarTwice f χ x (-y) = conj (helfferDbarTwice f χ x y) := by
  simp only [helfferDbarTwice, hEven, deriv_even_heightCutoff_neg hχ hEven,
    Complex.ofReal_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- The lower-strip integral is the conjugate of the corresponding
upper-strip integral at the negative characteristic frequency. -/
theorem integral_goeShiftCharacteristicResidual_lower_eq_conj_upper
    {n : ℕ} {f χ : ℝ → ℝ} (hf : Measurable f) (hχ : ContDiff ℝ 1 χ)
    (hEven : ∀ y, χ (-y) = χ y) {a b r H : ℝ} (hab : a ≤ b)
    (hr : 0 < r) (hrH : r ≤ H) (s : ℝ) :
    (∫ y in (-H)..(-r), ∫ x in a..b, helfferDbarTwice f χ x y *
      goeShiftCharacteristicComplexResidual n f s ((x : ℂ)+(y : ℂ)*Complex.I)) =
    conj (∫ y in r..H, ∫ x in a..b, helfferDbarTwice f χ x y *
      goeShiftCharacteristicComplexResidual n f (-s) ((x : ℂ)+(y : ℂ)*Complex.I)) := by
  let K (s x y : ℝ) := helfferDbarTwice f χ x y *
    goeShiftCharacteristicComplexResidual n f s ((x : ℂ)+(y : ℂ)*Complex.I)
  change (∫ y in (-H)..(-r), ∫ x in a..b, K s x y) =
    conj (∫ y in r..H, ∫ x in a..b, K (-s) x y)
  have hNeg := intervalIntegral.integral_comp_neg
    (a := r) (b := H) (f := fun y : ℝ => ∫ x in a..b, K s x y)
  rw [← hNeg]
  have hc {u v : ℝ} (huv : u ≤ v) (g : ℝ → ℂ) :
      (∫ t in u..v, conj (g t)) = conj (∫ t in u..v, g t) := by
    simp only [intervalIntegral.integral_of_le huv]
    exact integral_conj
  rw [← hc hrH]
  apply intervalIntegral.integral_congr
  intro y hy
  have hy₀ : y ≠ 0 := by
    rw [uIcc_of_le hrH] at hy
    exact (hr.trans_le hy.1).ne'
  change (∫ x in a..b, K s x (-y)) = conj (∫ x in a..b, K (-s) x y)
  rw [← hc hab]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [K, helfferDbarTwice_neg_height hχ hEven,
    goeShiftCharacteristicComplexResidual_neg_height hf s x hy₀, map_mul]

end LevyProbe
