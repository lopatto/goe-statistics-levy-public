module

public import Gaussian.GOEShiftDensityLaws
public import Gaussian.GOEShiftSemicircleQuadratic
public import Gaussian.GOEShiftVarianceDivided
public import Gaussian.ShiftHelfferWeightedTwoPoles

/-! Exact evaluation of the semicircle term in the characteristic-function
loop equation. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

/-- The deterministic semicircle resolvent response of the spectral test. -/
def goeSemicircleWeightedStieltjes (f : ℝ → ℝ) (E η : ℝ) : ℂ :=
  ∫ y, Complex.ofReal (semicircleDensity y * deriv f y) *
    helfferScalarResolvent y E η

/-- The centered GOE linear-statistic variance with the `β = 1` factor. -/
def goeShiftCharacteristicVariance (f : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi^2)) * goeShiftDifferenceEnergy f

/-- The deterministic response divided by the loop slope integrates to
π times the GOE variance when the full-plane doubled `∂̄` is used. -/
theorem integral_helfferDbarTwice_mul_goeSemicircleResponse
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) :
    let M (p : ℝ × ℝ) := goeSemicircleWeightedStieltjes f p.1 p.2 /
      ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I + 2 * goeSemicircleStieltjes p.1 p.2)
    Integrable (fun p => helfferDbarTwice f χ p.1 p.2 * M p) ∧
      (∫ p, helfferDbarTwice f χ p.1 p.2 * M p) =
        Complex.ofReal (Real.pi * goeShiftCharacteristicVariance f) := by
  intro M
  let μ := goeArcsineMeasure.prod goeSemicircleMeasure
  let W (v : ℝ × ℝ) := Complex.ofReal (deriv f v.2)
  let D (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2
  let R (x : ℝ) (p : ℝ × ℝ) := helfferScalarResolvent x p.1 p.2
  let H (p : ℝ × ℝ) := D p * ∫ v, W v * (R v.2 p * R v.1 p) ∂μ
  let J (v : ℝ × ℝ) := deriv f v.2 * spectralDividedDifference f v.1 v.2
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hW : Measurable W :=
    Complex.continuous_ofReal.measurable.comp (hf₁.continuous_deriv_one.measurable.comp measurable_snd)
  obtain ⟨C, hC⟩ := hfs.deriv.exists_bound_of_continuous hf₁.continuous_deriv_one
  have hC' (x : ℝ) : |deriv f x| ≤ C := by simpa only [Real.norm_eq_abs] using hC x
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hWC (v : ℝ × ℝ) : ‖W v‖ ≤ C := by
    simpa only [W, Complex.norm_real] using hC v.2
  have hNe : ∀ᵐ v ∂μ, v.2 ≠ v.1 := by
    dsimp only [μ]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd measurable_fst).compl).2
    filter_upwards with x
    rw [ae_iff]
    simpa only [not_not, Set.setOf_eq_eq_singleton] using goeSemicircleMeasure_singleton x
  have hH : Integrable H ∧ (∫ p, H p) =
      Complex.ofReal (2 * Real.pi) * ∫ v, W v *
        Complex.ofReal ((f v.2 - f v.1) / (v.1 - v.2)) ∂μ :=
    integral_helfferDbarTwice_mul_weighted_two_scalarResolvents hf hχ hfs hχs he hflat heven
      measurable_snd measurable_fst hNe hW hWC
  have hA (p : ℝ × ℝ) : (∫ x, R x p ∂goeArcsineMeasure) = goeArcsineStieltjes p.1 p.2 := by
    rw [integral_goeArcsineMeasure]
    rfl
  have hQ (p : ℝ × ℝ) : (∫ y, Complex.ofReal (deriv f y) * R y p ∂goeSemicircleMeasure) =
      goeSemicircleWeightedStieltjes f p.1 p.2 := by
    rw [integral_goeSemicircleMeasure, goeSemicircleWeightedStieltjes]
    apply integral_congr_ae
    filter_upwards with y
    simp only [Complex.real_smul, Complex.ofReal_mul, mul_assoc]
    rfl
  have hHM : (fun p => D p * M p) = fun p => -H p := by
    funext p
    by_cases hp : p.2 = 0
    · have hd : deriv χ 0 = 0 := deriv_helfferCutoff_eq_zero hflat (by simpa using he)
      simp [D, H, helfferDbarTwice, hp, hd]
    · have hProd : (∫ v, W v * (R v.2 p * R v.1 p) ∂μ) =
          goeArcsineStieltjes p.1 p.2 * goeSemicircleWeightedStieltjes f p.1 p.2 := by
        rw [← hA p, ← hQ p, ← integral_prod_mul]
        apply integral_congr_ae
        filter_upwards with v
        unfold W
        ring
      have hSlope := goeArcsineStieltjes_eq_neg_inv_semicircleSlope p.1 hp
        (goeSemicircleStieltjes_quadratic p.1 hp)
      change D p * M p = -(D p * ∫ v, W v * (R v.2 p * R v.1 p) ∂μ)
      rw [hProd, hSlope]
      dsimp only [M]
      rw [div_eq_mul_inv]
      ring
  have hJm : Measurable J :=
    (hf₁.continuous_deriv_one.measurable.comp measurable_snd).mul
      (measurable_spectralDividedDifference hf₁)
  have hJI : Integrable J μ := by
    refine (integrable_const (C*C)).mono' hJm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [show J v = deriv f v.2 * spectralDividedDifference f v.1 v.2 from rfl,
      Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hC' _) (abs_spectralDividedDifference_le hf₁ hC' _ _)
      (abs_nonneg _) hC₀
  have hJV : (∫ v, J v ∂μ) =
      ∫ x, goeArcsineDensity x *
        ∫ y, semicircleDensity y * deriv f y * spectralDividedDifference f x y := by
    rw [integral_prod _ hJI, integral_goeArcsineMeasure]
    apply integral_congr_ae
    filter_upwards with x
    change goeArcsineDensity x * (∫ y, J (x,y) ∂goeSemicircleMeasure) = _
    rw [integral_goeSemicircleMeasure]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    simp only [J, smul_eq_mul, ← mul_assoc]
  have hNeg : (∫ v, W v * Complex.ofReal ((f v.2 - f v.1) / (v.1 - v.2)) ∂μ) =
      -Complex.ofReal (∫ v, J v ∂μ) := by
    rw [← integral_complex_ofReal, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hNe] with v hv
    dsimp only [W, J]
    rw [spectralDividedDifference, if_neg hv, Complex.ofReal_mul]
    have hGap : (f v.2 - f v.1) / (v.1 - v.2) = -((f v.2 - f v.1) / (v.2 - v.1)) := by
      rw [← neg_sub v.2 v.1, div_neg]
    rw [hGap, Complex.ofReal_neg, mul_neg]
  refine ⟨by rw [hHM]; exact hH.1.neg, ?_⟩
  change (∫ p, D p * M p) = _
  rw [hHM, integral_neg, hH.2, hNeg, hJV]
  have hVar := twice_integral_arcsine_semicircle_dividedDifference_eq_goeShiftDifferenceEnergy hf₁ hC'
  change 2 * (∫ x, goeArcsineDensity x *
    ∫ y, semicircleDensity y * deriv f y * spectralDividedDifference f x y) =
      goeShiftCharacteristicVariance f at hVar
  rw [← hVar]
  push_cast
  ring

end LevyProbe
