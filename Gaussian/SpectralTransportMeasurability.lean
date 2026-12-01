module

public import Gaussian.SpectralMeasureFreeCDF
import Mathlib.MeasureTheory.Integral.Prod

/-! Measurability of the Stieltjes and logarithmic transforms of a transported reference measure. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The Stieltjes integral of a jointly measurable real transport through a fixed
label measure is jointly measurable in all the supplied parameters. -/
theorem measurable_spectralTransportStieltjes
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {ψ : Ω × X → ℝ} (hψ : Measurable ψ)
    {z : Ω → ℂ} (hz : Measurable z) :
    Measurable (fun ω => ∫ x, spectralCauchyKernel (z ω) (ψ (ω,x)) ∂μ) := by
  have hR : Measurable (fun u : Ω × X => (ψ u:ℂ)) := Complex.continuous_ofReal.measurable.comp hψ
  have hZ : Measurable (fun u : Ω × X => z u.1) := hz.comp measurable_fst
  have hK : Measurable (fun u : Ω × X => spectralCauchyKernel (z u.1) (ψ u)) := by
    unfold spectralCauchyKernel
    exact (hR.sub hZ).inv
  exact hK.stronglyMeasurable.integral_prod_right'.measurable

/-- The fixed-label integral equals the Stieltjes transform of the transported law. -/
theorem spectralMeasureStieltjes_map_eq_integral_transport
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {ψ : X → ℝ} (hψ : Measurable ψ)
    {z : ℂ} (hz : 0 < z.im) :
    spectralMeasureStieltjes (μ.map ψ) z = ∫ x, spectralCauchyKernel z (ψ x) ∂μ :=
  integral_map hψ.aemeasurable (continuous_spectralCauchyKernel hz).aestronglyMeasurable

/-- The logarithmic cumulative primitive is measurable in the transport, time,
external spectral argument and trial value simultaneously. -/
theorem measurable_spectralTransportFreeCDF
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {ψ : Ω × X → ℝ} (hψ : Measurable ψ)
    {t : Ω → ℝ} {z m : Ω → ℂ} (ht : Measurable t) (hz : Measurable z) (hm : Measurable m) :
    Measurable (fun ω => affineFreeCDFAt μ (fun x => ψ (ω,x)) (fun _ => 0) (t ω) 0 (z ω) (m ω)) := by
  let w (ω : Ω) := z ω+(t ω:ℂ)*m ω
  have htC : Measurable (fun ω => (t ω:ℂ)) := Complex.continuous_ofReal.measurable.comp ht
  have hw : Measurable w := hz.add (htC.mul hm)
  have hZ : Measurable (fun u : Ω × X => w u.1-(ψ u:ℂ)) :=
    (hw.comp measurable_fst).sub (Complex.continuous_ofReal.measurable.comp hψ)
  have hArg : Measurable (fun u : Ω × X => (Complex.log (w u.1-(ψ u:ℂ))).im) :=
    Complex.continuous_im.measurable.comp (Complex.measurable_log.comp hZ)
  have hInt : Measurable (fun ω : Ω => ∫ x, (Complex.log (w ω-(ψ (ω,x):ℂ))).im ∂μ) :=
    hArg.stronglyMeasurable.integral_prod_right'.measurable
  have hCorr : Measurable (fun ω : Ω => (((t ω:ℂ)*(m ω)^2)/2).im) :=
    Complex.continuous_im.measurable.comp ((htC.mul (hm.pow_const 2)).div_const _)
  simp only [affineFreeCDFAt,affineLogArgument,affineSpectralPosition,mul_zero,add_zero]
  change Measurable ((fun _ : Ω => (1:ℝ))-
    (fun ω => ((∫ x, (Complex.log (w ω-(ψ (ω,x):ℂ))).im ∂μ)+
      (((t ω:ℂ)*(m ω)^2)/2).im)/Real.pi))
  exact measurable_const.sub ((hInt.add hCorr).div_const Real.pi)

end LevyProbe
