module

public import Gaussian.GOEShiftComplexLoop
public import Gaussian.ShiftCharacteristicResidual

/-! The exact differential equation with the actual GOE variance and
holomorphic remainder. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

/-- The centered GOE characteristic function has the exact Gaussian
differential operator plus the integrated holomorphic covariance error. -/
theorem deriv_charFun_goe_centeredShift_add_variance_eq_helffer_residual
    (n : ℕ) {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) (s : ℝ) :
    let φ := charFun ((goe n).map (centeredShiftSpectralStatistic (goe n) f))
    let R (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2 *
      goeShiftCharacteristicComplexResidual n f s ((p.1 : ℂ)+(p.2 : ℂ)*Complex.I)
    Integrable R ∧ deriv φ s + (goeShiftCharacteristicVariance f * s) • φ s =
      (Complex.I / Complex.ofReal (2*Real.pi)) * ∫ p, R p := by
  intro φ R
  let μ := goe n
  let W := shiftSpectralPhase μ f s
  let M (p : ℝ × ℝ) := goeSemicircleWeightedStieltjes f p.1 p.2 /
    ((p.1 : ℂ)+(p.2 : ℂ)*Complex.I+2*goeSemicircleStieltjes p.1 p.2)
  have hM := integral_helfferDbarTwice_mul_goeSemicircleResponse hf hχ hfs hχs he hflat heven
  have hD := deriv_charFun_map_centeredShiftSpectralStatistic_add_variance_eq_helffer_residual
    (μ := μ) hf hχ hfs hχs he hflat heven s (goeShiftCharacteristicVariance f) hM.1 hM.2
  have hR : R = fun p => helfferDbarTwice f χ p.1 p.2 *
      (shiftResolventCovariance μ W p.1 p.2 - (2*Complex.I*(s : ℂ)*φ s) * M p) := by
    funext p
    by_cases hy : p.2 = 0
    · have hd : deriv χ 0 = 0 := deriv_helfferCutoff_eq_zero hflat (by simpa using he)
      simp [R, helfferDbarTwice, hy, hd]
    · change helfferDbarTwice f χ p.1 p.2 *
        goeShiftCharacteristicComplexResidual n f s ((p.1 : ℂ)+(p.2 : ℂ)*Complex.I) = _
      rw [goeShiftCharacteristicComplexResidual_eq_height n hf.continuous.measurable s p.1 hy]
      dsimp only [M, μ, W, φ]
      simp only [div_eq_mul_inv]
      ring
  rw [hR]
  exact hD

/-- Any extension of the test off the semicircle interval leaves the actual
GOE variance integral unchanged. -/
theorem goeShiftCharacteristicVariance_eq_of_eqOn {f g : ℝ → ℝ}
    (h : EqOn f g (Ioo (-2) 2)) :
    goeShiftCharacteristicVariance f = goeShiftCharacteristicVariance g := by
  unfold goeShiftCharacteristicVariance goeShiftDifferenceEnergy
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  simp only [mesoscopicDifferenceQuotientSq, h hx, h hy]

end LevyProbe
