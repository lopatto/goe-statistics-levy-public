module

public import Gaussian.AffineSpectralWeightedContinuity
public import Gaussian.SpectralMeasureStability

/-! Continuity of the explicit physical center-drift slope on positive-time carriers. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace LevyProbe

/-- The physical real center-rate derivative is continuous jointly in any continuously
varying label, energy and positive time. Nonsingularity follows from the same physical
scalar equation as for the fixed label derivative. -/
theorem continuous_affineSpectralCenterRateSlope_of_branch
    {X P : Type*} [MeasurableSpace X] [TopologicalSpace P]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    {D : ℝ} (hD : ∀ᵐ x ∂μ, |speed x| ≤ D)
    {a t E : P → ℝ} {m : P → ℂ}
    (ha : Continuous a) (ht : Continuous t) (hE : Continuous E) (hm : Continuous m)
    (hT : ∀ p, 0 < t p) (hM : ∀ p, 0 < (m p).im)
    (hFixed : ∀ p, m p = spectralMeasureStieltjes
      (μ.map (affineSpectralPosition base speed (a p))) ((E p:ℂ)+(t p:ℂ)*m p)) :
    let f (p : P) := affineSpectralKernel base speed (a p) ((E p:ℂ)+(t p:ℂ)*m p)
    let u (p : P) := (∫ x, (speed x:ℂ)*f p x ∂μ).im/(m p).im
    let K (p : P) := ∫ x, (f p x)^2 ∂μ
    let R (p : P) := ∫ x, (speed x:ℂ)*(f p x)^2 ∂μ
    Continuous (fun p => (((((u p:ℂ)*K p)-R p)/(1-(t p:ℂ)*K p))).re) := by
  intro f u K R
  let w (p : P) := (E p:ℂ)+(t p:ℂ)*m p
  have hw : Continuous w := (Complex.continuous_ofReal.comp hE).add
    ((Complex.continuous_ofReal.comp ht).mul hm)
  have hPos (p : P) : 0 < (w p).im := by
    rw [show w p = (E p:ℂ)+(t p:ℂ)*m p from rfl,Complex.add_im,
      Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
    exact mul_pos (hT p) (hM p)
  let q (x : X) : ℂ := (speed x:ℂ)
  have hq : Measurable q := Complex.continuous_ofReal.measurable.comp hSpeed
  have hqD : ∀ᵐ x ∂μ, ‖q x‖ ≤ D := hD.mono fun _ hx => by
    simpa only [q,Complex.norm_real,Real.norm_eq_abs] using hx
  have hFirst : Continuous (fun p : P => ∫ x, q x*f p x ∂μ) := by
    simpa only [pow_one] using continuous_affineSpectralKernel_weighted_pow_integral μ hBase hSpeed
      hq hqD 1 ha hw hPos
  have hK : Continuous K := by
    simpa only [one_mul] using continuous_affineSpectralKernel_weighted_pow_integral μ hBase hSpeed
      (q:=fun _ => (1:ℂ)) measurable_const (Q:=1) (ae_of_all _ fun _ => by simp) 2 ha hw hPos
  have hR : Continuous R :=
    continuous_affineSpectralKernel_weighted_pow_integral μ hBase hSpeed hq hqD 2 ha hw hPos
  have hU : Continuous u := (Complex.continuous_im.comp hFirst).div
    (Complex.continuous_im.comp hm) (fun p => (hM p).ne')
  have hDen (p : P) : (1:ℂ)-(t p:ℂ)*K p ≠ 0 := by
    let ν := μ.map (affineSpectralPosition base speed (a p))
    have hMap := measurable_affineSpectralPosition hBase hSpeed (a p)
    let _ : IsProbabilityMeasure ν :=
      ⟨by rw [show ν = μ.map (affineSpectralPosition base speed (a p)) from rfl,
        Measure.map_apply hMap MeasurableSet.univ,preimage_univ,measure_univ]⟩
    have hEq : (∫ x, (spectralCauchyKernel (w p) x)^2 ∂ν) = K p :=
      integral_map hMap.aemeasurable
        (((continuous_spectralCauchyKernel (hPos p)).pow 2).aestronglyMeasurable)
    rw [← hEq]
    exact subordination_denominator_ne_zero ν (z:=(E p:ℂ)) (by rw [Complex.ofReal_im]) (hT p)
      (hPos p) rfl (hFixed p)
  apply Complex.continuous_re.comp
  exact (((Complex.continuous_ofReal.comp hU).mul hK).sub hR).div
    (continuous_const.sub ((Complex.continuous_ofReal.comp ht).mul hK)) hDen

end LevyProbe
