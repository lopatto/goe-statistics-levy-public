module

public import Gaussian.ShiftHelfferFull

/-! Expectation may be interchanged with the Helffer–Sjöstrand integral for
integrable complex weights and arbitrary measurable spectral parameters. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

/-- The scalar formula is integrable after taking an integrable weighted
expectation, uniformly over the random scalar spectral parameter. -/
theorem integral_helfferDbarTwice_mul_weighted_resolvent_of_integrable_weight
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) {v : Ω → ℝ} (hv : Measurable v)
    {W : Ω → ℂ} (hW : Measurable W) (hWI : Integrable W μ) :
    let H (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2 *
      ∫ w, W w * helfferScalarResolvent (v w) p.1 p.2 ∂μ
    Integrable H ∧ (∫ p, H p) =
      Complex.ofReal (2 * Real.pi) * ∫ w, W w * (f (v w) : ℂ) ∂μ := by
  intro H
  let D (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2
  let G (p : ℝ × ℝ) (w : Ω) := helfferScalarResolvent (v w) p.1 p.2
  let B (p : ℝ × ℝ) := helfferDbarTwiceMajorant f χ e p.1 p.2
  let Q (p : (ℝ × ℝ) × Ω) := D p.1 * (W p.2 * G p.1 p.2)
  have hBint : Integrable B := integrable_helfferDbarTwiceMajorant hf hχ hfs hχs e
  have hQm : Measurable Q := by
    have hf' : ContDiff ℝ 1 (deriv f) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
    have hf'' : Continuous (deriv (deriv f)) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0 + 1) (deriv f) from hf')).2.2.continuous
    have hχ' : Continuous (deriv χ) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0 + 1) χ from hχ)).2.2.continuous
    have := hf.continuous
    have := hf'.continuous
    have := hχ.continuous
    unfold Q D G helfferDbarTwice helfferScalarResolvent
    fun_prop
  have hQi : Integrable Q (volume.prod μ) := by
    refine (hBint.mul_prod hWI.norm).mono' hQm.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    change ‖D p.1 * (W p.2 * G p.1 p.2)‖ ≤ B p.1 * ‖W p.2‖
    rw [show D p.1*(W p.2*G p.1 p.2) = (D p.1*G p.1 p.2)*W p.2 by ring,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_helfferDbarTwice_mul_resolvent_le he
        (fun y hy => deriv_helfferCutoff_eq_zero hflat hy) (v p.2) p.1.1 p.1.2)
      (norm_nonneg _)
  have hInner (p : ℝ × ℝ) : (∫ w, Q (p,w) ∂μ) = H p := by
    change (∫ w, D p * (W w * G p w) ∂μ) = D p * ∫ w, W w * G p w ∂μ
    rw [integral_const_mul]
  refine ⟨by simpa only [hInner] using hQi.integral_prod_left, ?_⟩
  calc
    (∫ p, H p) = ∫ p, ∫ w, Q (p,w) ∂μ := by simp only [hInner]
    _ = ∫ w, ∫ p, Q (p,w) ∂volume ∂μ := integral_integral_swap hQi
    _ = ∫ w, W w * (∫ p, D p * G p w) ∂μ := by
      apply integral_congr_ae
      filter_upwards with w
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun p => by change D p * (W w * G p w) = _; ring)
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with w
      change W w * (∫ p : ℝ × ℝ, helfferDbarTwice f χ p.1 p.2 *
        helfferScalarResolvent (v w) p.1 p.2) = Complex.ofReal (2 * Real.pi) * (W w * (f (v w) : ℂ))
      rw [integral_helfferDbarTwice_resolvent hf hχ hfs hχs he hflat heven,
        Complex.ofReal_mul]
      ring

/-- The scalar formula is integrable after taking a bounded weighted
expectation, uniformly over the random scalar spectral parameter. -/
theorem integral_helfferDbarTwice_mul_weighted_resolvent
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) {v : Ω → ℝ} (hv : Measurable v)
    {W : Ω → ℂ} (hW : Measurable W) {M : ℝ} (hM : 0 ≤ M) (hMW : ∀ w, ‖W w‖ ≤ M) :
    let H (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2 *
      ∫ w, W w * helfferScalarResolvent (v w) p.1 p.2 ∂μ
    Integrable H ∧ (∫ p, H p) =
      Complex.ofReal (2 * Real.pi) * ∫ w, W w * (f (v w) : ℂ) ∂μ := by
  have hWI : Integrable W μ := (integrable_const M).mono hW.aestronglyMeasurable
    (ae_of_all _ fun w => by simpa only [Real.norm_of_nonneg hM] using hMW w)
  exact integral_helfferDbarTwice_mul_weighted_resolvent_of_integrable_weight hf hχ hfs hχs he hflat heven hv hW hWI

end LevyProbe
