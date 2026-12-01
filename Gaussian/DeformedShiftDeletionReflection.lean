module

public import Gaussian.DeformedShiftCovarianceHolomorphic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A real tilt makes the exact Helffer–Sjöstrand deletion integrand
conjugate across the real axis. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace LevyProbe

/-- Both the full and genuinely deleted traces reflect exactly. -/
theorem deformedShiftDeletionTrace_conj {n : ℕ} (i : Fin n)
    {z : ℂ} (hz : z.im ≠ 0) (w : UpperEntries n) :
    deformedShiftDeletionTrace i (conj z) w = conj (deformedShiftDeletionTrace i z w) := by
  simp only [deformedShiftDeletionTrace_eq_normalized,Complex.conj_re,Complex.conj_im,
    traceResolvent_reflect_height,normalizedMinorResolventTrace_reflect_height _ _ _ hz,
    map_mul,map_sub,map_natCast]

/-- Under a real tilt, exact centering and the complex integral commute
with spectral reflection. -/
theorem deformedShiftComplexDeletionCovariance_conj
    {n : ℕ} (μ : Measure (UpperEntries n)) (i : Fin n)
    {W : UpperEntries n → ℂ} (hW : ∀ w, (W w).im = 0)
    {z : ℂ} (hz : z.im ≠ 0) :
    deformedShiftComplexDeletionCovariance μ i W (conj z) =
      conj (deformedShiftComplexDeletionCovariance μ i W z) := by
  have hR (w : UpperEntries n) : conj (W w) = W w := by
    apply Complex.ext <;> simp [hW w]
  unfold deformedShiftComplexDeletionCovariance
  simp_rw [deformedShiftDeletionTrace_conj i hz,integral_conj,← map_sub]
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with w
  rw [map_mul,hR w]

/-- The real cutoff is even and its derivative odd, giving the exact
same conjugation for the doubled almost-analytic numerator. -/
theorem helfferDbarTwice_conj_height {f χ : ℝ → ℝ}
    (hχ : ∀ y, χ (-y) = χ y) (x y : ℝ) :
    helfferDbarTwice f χ x (-y) = conj (helfferDbarTwice f χ x y) := by
  have hd : deriv χ (-y) = -deriv χ y := by
    have h := congrArg (fun f : ℝ → ℝ => deriv f y) (funext hχ)
    rw [deriv_comp_neg] at h
    exact (neg_eq_iff_eq_neg).mp h
  simp only [helfferDbarTwice,hχ,hd,Complex.ofReal_neg,map_mul,map_add,Complex.conj_ofReal,Complex.conj_I]
  ring

/-- At each nonzero height, the full weighted integrand is the conjugate
of its value at the reflected point. -/
theorem helfferDbarTwice_mul_deformedShiftComplexDeletionCovariance_reflect
    {n : ℕ} (μ : Measure (UpperEntries n)) (i : Fin n)
    {W : UpperEntries n → ℂ} (hW : ∀ w, (W w).im = 0)
    {f χ : ℝ → ℝ} (hχ : ∀ y, χ (-y) = χ y) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    helfferDbarTwice f χ x (-y)*
      deformedShiftComplexDeletionCovariance μ i W ((x : ℂ)+((-y : ℝ) : ℂ)*Complex.I) =
      conj (helfferDbarTwice f χ x y*
        deformedShiftComplexDeletionCovariance μ i W ((x : ℂ)+(y : ℂ)*Complex.I)) := by
  let z := (x : ℂ)+(y : ℂ)*Complex.I
  have hz : z.im ≠ 0 := by simpa [z,Complex.mul_im] using hy
  have he : (x : ℂ)+((-y : ℝ) : ℂ)*Complex.I = conj z := by
    simp only [z,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
    ring
  rw [he,helfferDbarTwice_conj_height hχ,deformedShiftComplexDeletionCovariance_conj μ i hW hz,map_mul]

end LevyProbe
