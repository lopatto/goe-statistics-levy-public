module

public import Gaussian.GOESpectralPhase

/-! Turning an integrable resolvent covariance error into the characteristic
differential error used by the Gaussian integrating factor. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

/-- The integrated difference between the weighted resolvent and its main
term is exactly the centered characteristic differential error. -/
theorem deriv_charFun_map_centeredShiftSpectralStatistic_add_variance_eq_helffer_residual
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsFiniteMeasure μ]
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) (s v : ℝ)
    {M : ℝ × ℝ → ℂ}
    (hMI : Integrable (fun p => helfferDbarTwice f χ p.1 p.2 * M p))
    (hM : (∫ p : ℝ × ℝ, helfferDbarTwice f χ p.1 p.2 * M p) =
      Complex.ofReal (Real.pi * v)) :
    let φ := charFun (μ.map (centeredShiftSpectralStatistic μ f))
    let W := shiftSpectralPhase μ f s
    let R (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2 *
      (shiftResolventCovariance μ W p.1 p.2 -
        (2 * Complex.I * (s : ℂ) * φ s) * M p)
    Integrable R ∧ deriv φ s + (v * s) • φ s =
      (Complex.I / Complex.ofReal (2 * Real.pi)) * ∫ p, R p := by
  intro φ W F
  let D (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2
  let P (p : ℝ × ℝ) := D p * shiftResolventCovariance μ W p.1 p.2
  let B (p : ℝ × ℝ) := D p * M p
  let a := 2 * Complex.I * (s : ℂ) * φ s
  let R (p : ℝ × ℝ) := P p - a * B p
  let c := Complex.I / Complex.ofReal (2 * Real.pi)
  have hW : Measurable W := measurable_shiftSpectralPhase μ hf.continuous.measurable s
  have hWb (w : UpperEntries n) : ‖W w‖ ≤ 1 := (norm_shiftSpectralPhase μ f s w).le
  have hPI : Integrable P :=
    (integral_helfferDbarTwice_mul_shiftResolventCovariance hf hχ hfs hχs he hflat heven
      hW zero_le_one hWb).1
  have hEq : deriv φ s = c * ∫ p, P p :=
    deriv_charFun_map_centeredShiftSpectralStatistic_helffer hf hχ hfs hχs he hflat heven s
  have hRVal : (∫ p, R p) = (∫ p, P p) - a * Complex.ofReal (Real.pi * v) := by
    change (∫ p, P p - a * B p) = _
    rw [integral_sub hPI (hMI.const_mul a), integral_const_mul]
    exact congrArg (fun z => (∫ p, P p) - a * z) hM
  have hπ : Complex.ofReal Real.pi ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hA : c * (a * Complex.ofReal (Real.pi * v)) = -((v * s) • φ s) := by
    calc
      _ = (Complex.I * Complex.I) * ((v * s) • φ s) := by
        dsimp only [c, a]
        simp only [Complex.real_smul, Complex.ofReal_mul]
        push_cast
        field_simp [hπ]
      _ = _ := by rw [Complex.I_mul_I, neg_one_mul]
  have hDiff : deriv φ s + (v * s) • φ s = c * ∫ p, R p := by
    rw [hEq, hRVal, mul_sub, hA, sub_neg_eq_add]
  have hR : F = R := by
    funext p
    dsimp only [F,R,P,B]
    ring
  rw [hR]
  exact ⟨hPI.sub (hMI.const_mul a), hDiff⟩

/-- A weighted resolvent covariance approximation with an integrable error
envelope yields the exact differential-error bound for the centered statistic. -/
theorem norm_deriv_charFun_map_centeredShiftSpectralStatistic_add_variance_le
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsFiniteMeasure μ]
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) (s v : ℝ)
    {M : ℝ × ℝ → ℂ} {K : ℝ × ℝ → ℝ}
    (hMI : Integrable (fun p => helfferDbarTwice f χ p.1 p.2 * M p))
    (hM : (∫ p : ℝ × ℝ, helfferDbarTwice f χ p.1 p.2 * M p) =
      Complex.ofReal (Real.pi * v))
    (hKI : Integrable K)
    (hK :
      let W := shiftSpectralPhase μ f s
      let φ := charFun (μ.map (centeredShiftSpectralStatistic μ f))
      ∀ᵐ p : ℝ × ℝ ∂volume, ‖helfferDbarTwice f χ p.1 p.2 *
        (shiftResolventCovariance μ W p.1 p.2 -
          (2 * Complex.I * (s : ℂ) * φ s) * M p)‖ ≤ K p) :
    let φ := charFun (μ.map (centeredShiftSpectralStatistic μ f))
    ‖deriv φ s + (v * s) • φ s‖ ≤ (2 * Real.pi)⁻¹ * ∫ p, K p := by
  intro φ
  have h := deriv_charFun_map_centeredShiftSpectralStatistic_add_variance_eq_helffer_residual
    (μ := μ) hf hχ hfs hχs he hflat heven s v hMI hM
  rw [h.2, norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), one_div]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hKI hK) (by positivity)

end LevyProbe
