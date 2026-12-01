module

public import Gaussian.ShiftHelfferTwoPoleIntegrability

/-! Fubini for the weighted two-pole form of the variance integral. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

/-- A bounded complex weight can accompany the two spectral parameters.
Equality of the poles may be discarded on a set of measure zero. -/
theorem integral_helfferDbarTwice_mul_weighted_two_scalarResolvents
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y)
    {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hab : ∀ᵐ w ∂μ, a w ≠ b w) {W : Ω → ℂ}
    (hW : Measurable W) {M : ℝ} (hM : ∀ w, ‖W w‖ ≤ M) :
    let H (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2 *
      ∫ w, W w * (helfferScalarResolvent (a w) p.1 p.2 *
        helfferScalarResolvent (b w) p.1 p.2) ∂μ
    Integrable H ∧ (∫ p, H p) =
      Complex.ofReal (2 * Real.pi) * ∫ w, W w * Complex.ofReal ((f (a w) - f (b w)) /
        (b w - a w)) ∂μ := by
  intro H
  let D (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2
  let G (p : ℝ × ℝ) (w : Ω) := helfferScalarResolvent (a w) p.1 p.2 *
    helfferScalarResolvent (b w) p.1 p.2
  let Q (p : (ℝ × ℝ) × Ω) := D p.1 * (W p.2 * G p.1 p.2)
  have hQ : Integrable Q (volume.prod μ) := by
    have hZ := integrable_helfferDbarTwice_mul_two_scalarResolvents_of_measurable
      (μ := μ) hf hχ hfs hχs he hflat ha hb
    have hBound : ∀ᵐ p : (ℝ × ℝ) × Ω ∂volume.prod μ, ‖W p.2‖ ≤ M :=
      ae_of_all _ fun p => hM p.2
    have hMul := hZ.mul_bdd (hW.comp measurable_snd).aestronglyMeasurable hBound
    exact hMul.congr (ae_of_all _ fun p => by
      change (D p.1 * G p.1 p.2) * W p.2 = D p.1 * (W p.2 * G p.1 p.2)
      ring)
  have hInner (p : ℝ × ℝ) : (∫ w, Q (p,w) ∂μ) = H p := by
    change (∫ w, D p * (W w * G p w) ∂μ) = D p * ∫ w, W w * G p w ∂μ
    rw [integral_const_mul]
  refine ⟨by simpa only [hInner] using hQ.integral_prod_left, ?_⟩
  calc
    (∫ p, H p) = ∫ p, ∫ w, Q (p,w) ∂μ := by simp only [hInner]
    _ = ∫ w, ∫ p, Q (p,w) ∂volume ∂μ := integral_integral_swap hQ
    _ = ∫ w, W w * (∫ p, D p * G p w) ∂μ := by
      apply integral_congr_ae
      filter_upwards with w
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun p => by change D p * (W w * G p w) = _; ring)
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hab] with w hw
      change W w * (∫ p : ℝ × ℝ, helfferDbarTwice f χ p.1 p.2 *
        (helfferScalarResolvent (a w) p.1 p.2 * helfferScalarResolvent (b w) p.1 p.2)) = _
      rw [(integral_helfferDbarTwice_mul_two_scalarResolvents hf hχ hfs hχs he hflat heven hw).2,
        Complex.ofReal_mul]
      ring

end LevyProbe
