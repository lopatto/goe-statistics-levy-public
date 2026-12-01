module

public import Gaussian.DeformedShiftVarianceContourHilbertKernel
public import Mathlib.MeasureTheory.Integral.Prod

/-! The two mixed contours yield the positive Hilbert kernel with the
finite characteristic covariance normalization. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

theorem re_integral_integral_deformedShiftVarianceContour_physicalPole
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a b ε : ℝ} (hε : ε ≠ 0) :
    (∫ y in Icc a b, ∫ x in Icc a b, (f x:ℂ)*(g y:ℂ)*
      (((x-y:ℝ):ℂ)+(ε:ℂ)*Complex.I)⁻¹).re =
      ∫ x in Icc a b, f x*(∫ y in Icc a b, g y*deformedShiftVarianceContourHilbertKernel ε (x-y)) := by
  let S := Icc a b
  let μ := (volume : Measure ℝ).restrict S
  let D (p : ℝ×ℝ) : ℂ := ((p.1-p.2:ℝ):ℂ)+(ε:ℂ)*Complex.I
  let K (p : ℝ×ℝ) : ℂ := (f p.1:ℂ)*(g p.2:ℂ)*(D p)⁻¹
  have hD : Continuous D := by unfold D; fun_prop
  have hD₀ (p : ℝ×ℝ) : D p ≠ 0 := by
    intro h
    apply hε
    simpa [D,Complex.mul_im] using congrArg Complex.im h
  have hK : Continuous K :=
    (((Complex.continuous_ofReal.comp (hf.comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp (hg.comp continuous_snd))).mul (hD.inv₀ hD₀))
  have hKI : Integrable K (μ.prod μ) := by
    dsimp only [μ]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hK.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  change (∫ y, (∫ x, K (x,y) ∂μ) ∂μ).re = _
  have hOuter : (∫ x, (∫ y, K (x,y) ∂μ).re ∂μ) =
      (∫ x, (∫ y, K (x,y) ∂μ) ∂μ).re :=
    integral_re (MeasureTheory.Integrable.integral_prod_left hKI)
  rw [← integral_prod_symm K hKI,integral_prod K hKI,← hOuter]
  apply integral_congr_ae
  filter_upwards with x
  have hSX : Integrable (fun y => K (x,y)) μ :=
    (hK.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  have hInner : (∫ y, (K (x,y)).re ∂μ) = (∫ y, K (x,y) ∂μ).re :=
    integral_re hSX
  rw [← hInner]
  simp_rw [K,D,← Complex.ofReal_mul,Complex.re_ofReal_mul,
    re_inv_deformedShiftVarianceContour_physicalPole]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by ring)

def deformedShiftVarianceContourMixedPhysical (f g : ℝ → ℝ) (a b ε : ℝ) : ℂ :=
  (∫ y in Icc a b, ∫ x in Icc a b, (f x:ℂ)*(g y:ℂ)*
    (((x-y:ℝ):ℂ)+((2*ε:ℝ):ℂ)*Complex.I)⁻¹) +
  (∫ y in Icc a b, ∫ x in Icc a b, (f x:ℂ)*(g y:ℂ)*
    (((x-y:ℝ):ℂ)+((-2*ε:ℝ):ℂ)*Complex.I)⁻¹)

/-- The variance coefficient of the summed two mixed poles is `1/π^2`
times the positive Hilbert quantity. -/
theorem deformedShiftVarianceContourMixedPhysical_real_normalization
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (a b : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    (1/(2*Real.pi^2))*(deformedShiftVarianceContourMixedPhysical f g a b ε).re =
      (1/Real.pi^2)*(∫ x in Icc a b, f x*(∫ y in Icc a b,
        g y*deformedShiftVarianceContourHilbertKernel (2*ε) (x-y))) := by
  unfold deformedShiftVarianceContourMixedPhysical
  rw [Complex.add_re,re_integral_integral_deformedShiftVarianceContour_physicalPole hf hg
    (by positivity : (2:ℝ)*ε ≠ 0),re_integral_integral_deformedShiftVarianceContour_physicalPole hf hg
    (mul_ne_zero (by norm_num) hε.ne')]
  have hEven (d : ℝ) : deformedShiftVarianceContourHilbertKernel (-2*ε) d =
      deformedShiftVarianceContourHilbertKernel (2*ε) d := by
    unfold deformedShiftVarianceContourHilbertKernel
    rw [show -2*ε = -(2*ε) by ring,neg_sq]
  simp_rw [hEven]
  ring

end LevyProbe
