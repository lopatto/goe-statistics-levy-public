module

public import Gaussian.ShiftHelfferWeightedTrace
public import Gaussian.ShiftCharacteristicLaw
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The centered weighted trace identity and starting characteristic
function derivative for the shift CLT. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace LevyProbe

/-- The fluctuation of the unnormalized spectral statistic about its expectation. -/
def centeredShiftSpectralStatistic {n : ℕ} (μ : Measure (UpperEntries n))
    (f : ℝ → ℝ) (w : UpperEntries n) : ℝ :=
  shiftSpectralStatistic f w - ∫ v, shiftSpectralStatistic f v ∂μ

/-- The expectation of a test against the centered resolvent trace, expressed
algebraically so that it has a total value at real spectral parameters. -/
def shiftResolventCovariance {n : ℕ} (μ : Measure (UpperEntries n))
    (W : UpperEntries n → ℂ) (E η : ℝ) : ℂ :=
  (∫ w, W w * Matrix.trace (resolventMatrix w E η) ∂μ) -
    (∫ w, W w ∂μ) * ∫ w, Matrix.trace (resolventMatrix w E η) ∂μ

theorem integrable_shiftSpectralStatistic_of_bounded {n : ℕ} {μ : Measure (UpperEntries n)}
    [IsFiniteMeasure μ] {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable (shiftSpectralStatistic f) μ := by
  refine (integrable_const ((n : ℝ) * C)).mono'
    (measurable_shiftSpectralStatistic hf).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs]
  exact abs_shiftSpectralStatistic_le hC w

/-- Centering commutes with the Helffer–Sjöstrand representation, including
the expectation of a bounded complex weight. -/
theorem integral_helfferDbarTwice_mul_shiftResolventCovariance
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsFiniteMeasure μ]
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y)
    {W : UpperEntries n → ℂ} (hW : Measurable W) {M : ℝ} (hM : 0 ≤ M) (hMW : ∀ w, ‖W w‖ ≤ M) :
    let H (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2 * shiftResolventCovariance μ W p.1 p.2
    Integrable H ∧ (∫ p, H p) =
      Complex.ofReal (2 * Real.pi) * ∫ w, W w * (centeredShiftSpectralStatistic μ f w : ℂ) ∂μ := by
  intro H
  let D (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2
  let G (p : ℝ × ℝ) (w : UpperEntries n) := Matrix.trace (resolventMatrix w p.1 p.2)
  let Ew := ∫ w, W w ∂μ
  let U (p : ℝ × ℝ) := D p * ∫ w, W w * G p w ∂μ
  let V (p : ℝ × ℝ) := D p * ∫ w, G p w ∂μ
  let A := shiftSpectralStatistic (n := n) f
  let Ea := ∫ w, A w ∂μ
  let T := Complex.ofReal (2 * Real.pi)
  have hU := integral_helfferDbarTwice_mul_weighted_trace (μ := μ) hf hχ hfs hχs he hflat heven
    hW hM hMW
  have hV := integral_helfferDbarTwice_mul_weighted_trace (μ := μ) hf hχ hfs hχs he hflat heven
    (W := fun _ => 1) measurable_const zero_le_one (fun _ => norm_one.le)
  have hUI : Integrable U := hU.1
  have hVI : Integrable V := by simpa only [V, D, G, one_mul] using hV.1
  have hUval : (∫ p, U p) = T * ∫ w, W w * (A w : ℂ) ∂μ := hU.2
  have hVval : (∫ p, V p) = T * (Ea : ℂ) := by
    simpa only [V, D, G, A, Ea, T, one_mul, integral_complex_ofReal] using hV.2
  have hH : H = fun p => U p - Ew * V p := by
    funext p
    change D p * ((∫ w, W w * G p w ∂μ) - Ew * ∫ w, G p w ∂μ) =
      D p * (∫ w, W w * G p w ∂μ) - Ew * (D p * ∫ w, G p w ∂μ)
    ring
  have hWI : Integrable W μ :=
    (integrable_const M).mono' hW.aestronglyMeasurable (ae_of_all _ hMW)
  obtain ⟨C, hC⟩ := hfs.exists_bound_of_continuous hf.continuous
  have hAI : Integrable A μ :=
    integrable_shiftSpectralStatistic_of_bounded hf.continuous.measurable (by
      simpa only [Real.norm_eq_abs] using hC)
  have hWA : Integrable (fun w => W w * (A w : ℂ)) μ :=
    (Complex.ofRealCLM.integrable_comp hAI).bdd_mul hW.aestronglyMeasurable (ae_of_all _ hMW)
  have hZ (w : UpperEntries n) :
      W w * (centeredShiftSpectralStatistic μ f w : ℂ) =
        W w * (A w : ℂ) - W w * (Ea : ℂ) := by
    change W w * ((A w - Ea : ℝ) : ℂ) = _
    rw [Complex.ofReal_sub, mul_sub]
  refine ⟨?_, ?_⟩
  · rw [hH]
    exact hUI.sub (hVI.const_mul Ew)
  rw [hH, integral_sub hUI (hVI.const_mul Ew), integral_const_mul, hUval, hVval]
  simp_rw [hZ]
  rw [integral_sub hWA (hWI.mul_const (Ea : ℂ)), integral_mul_const]
  change T * (∫ w, W w * (A w : ℂ) ∂μ) - Ew * (T * (Ea : ℂ)) =
    T * ((∫ w, W w * (A w : ℂ) ∂μ) - Ew * (Ea : ℂ))
  ring

/-- LSY v4 (6.42), with the explicit doubled Wirtinger numerator and
the finite-matrix characteristic function of the actual observation. -/
theorem deriv_charFun_map_centeredShiftSpectralStatistic_helffer
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsFiniteMeasure μ]
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) (s : ℝ) :
    let Z := centeredShiftSpectralStatistic μ f
    let W (w : UpperEntries n) := Complex.exp (((s * Z w : ℝ) : ℂ) * Complex.I)
    deriv (charFun (μ.map Z)) s = (Complex.I / Complex.ofReal (2 * Real.pi)) *
      ∫ p : ℝ × ℝ, helfferDbarTwice f χ p.1 p.2 * shiftResolventCovariance μ W p.1 p.2 := by
  intro Z W
  obtain ⟨C, hC⟩ := hfs.exists_bound_of_continuous hf.continuous
  have hAI : Integrable (shiftSpectralStatistic f) μ :=
    integrable_shiftSpectralStatistic_of_bounded hf.continuous.measurable (by
      simpa only [Real.norm_eq_abs] using hC)
  have hZm : Measurable Z :=
    (measurable_shiftSpectralStatistic hf.continuous.measurable).sub_const _
  have hZI : Integrable Z μ := hAI.sub (integrable_const _)
  have hWm : Measurable W := by unfold W; fun_prop
  have hWb (w : UpperEntries n) : ‖W w‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I _).le
  have hMapMoment : MemLp (id : ℝ → ℝ) 1 (μ.map Z) := by
    refine memLp_one_iff_integrable.mpr ((integrable_map_measure
      measurable_id.aestronglyMeasurable hZm.aemeasurable).mpr ?_)
    exact hZI
  have hCF := deriv_charFun_eq_integral_exp_mul hMapMoment s
  have hΦ : Measurable (fun x : ℝ => (x : ℂ) * Complex.exp (s * x * Complex.I)) := by fun_prop
  rw [integral_map hZm.aemeasurable hΦ.aestronglyMeasurable] at hCF
  have hSR : (∫ p : ℝ × ℝ, helfferDbarTwice f χ p.1 p.2 * shiftResolventCovariance μ W p.1 p.2) =
      Complex.ofReal (2 * Real.pi) * ∫ w, W w * (Z w : ℂ) ∂μ :=
    (integral_helfferDbarTwice_mul_shiftResolventCovariance hf hχ hfs hχs he hflat heven
      hWm zero_le_one hWb).2
  have hCF' : deriv (charFun (μ.map Z)) s = Complex.I * ∫ w, W w * (Z w : ℂ) ∂μ := by
    rw [hCF]
    congr 1
    apply integral_congr_ae
    filter_upwards with w
    change (Z w : ℂ) * Complex.exp ((s : ℂ) * (Z w : ℂ) * Complex.I) =
      W w * (Z w : ℂ)
    unfold W
    push_cast
    exact mul_comm _ _
  rw [hCF', hSR]
  have hπ : Complex.ofReal (2 * Real.pi) ≠ 0 := by
    exact_mod_cast (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_pos.ne')
  field_simp

end LevyProbe
