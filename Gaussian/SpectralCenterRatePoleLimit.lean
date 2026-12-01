module

public import Gaussian.SpectralCenterRateInitialLimit
public import Gaussian.SpectralMeasureComplexLipschitz
import Mathlib.Analysis.Complex.Convex

/-! The initial squared pole bound yields a continuous mixed center rate at time zero. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace LevyProbe

/-- The squared Stieltjes pole estimate is the ordinary Lipschitz bound on
the initial upper half-ball, with the same constant. -/
theorem lipschitzOnWith_spectralMeasureStieltjes_of_pole_bound
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (E R : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hPole : ∀ w ∈ Metric.ball (E:ℂ) R ∩ {z : ℂ | 0 < z.im},
      ‖∫ x, (spectralCauchyKernel w x)^2 ∂μ‖ ≤ B) :
    LipschitzOnWith (Real.toNNReal B) (spectralMeasureStieltjes μ)
      (Metric.ball (E:ℂ) R ∩ {z : ℂ | 0 < z.im}) := by
  let U := Metric.ball (E:ℂ) R ∩ {z : ℂ | 0 < z.im}
  have hU : Convex ℝ U := (convex_ball (E:ℂ) R).inter (convex_halfSpace_im_gt 0)
  apply LipschitzOnWith.of_dist_le_mul
  intro w hw v hv
  rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal B hB]
  refine norm_spectralMeasureStieltjes_sub_le_of_segment_bound μ hw.2 hv.2 B ?_
  intro r hr
  apply hPole
  have h : v+(r:ℂ)*(w-v) = (1-r) • v+r • w := by
    rw [Complex.real_smul,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [h]
  exact hU hv hw (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)

/-- The physical mixed center rate has a finite initial value obtained
from the same initial squared-pole bound used for the interior density.
This supplies the zero-time continuity input for the measurable rate path. -/
theorem exists_tendsto_physicalCenterRate_of_pole_bound
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {T : ℝ}
    {E : ℝ → ℝ} {E₀ : ℝ} {m : ℝ → ℂ}
    (hE : Tendsto E (𝓝[Ioc 0 T] 0) (𝓝 E₀))
    (hPos : ∀ t ∈ Ioc 0 T, 0 < (m t).im)
    (hEq : ∀ t ∈ Ioc 0 T, spectralMeasureStieltjes μ ((E t:ℂ)+(t:ℂ)*m t) = m t)
    {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hPole : ∀ w ∈ Metric.ball (E₀:ℂ) R ∩ {z : ℂ | 0 < z.im},
      ‖∫ x, (spectralCauchyKernel w x)^2 ∂μ‖ ≤ B) :
    ∃ m₀ : ℂ,
      Tendsto (spectralMeasureStieltjes μ)
        (𝓝[Metric.ball (E₀:ℂ) R ∩ {z : ℂ | 0 < z.im}] (E₀:ℂ)) (𝓝 m₀) ∧
      Tendsto m (𝓝[Ioc 0 T] 0) (𝓝 m₀) ∧
      Tendsto (fun t => (m t).re) (𝓝[Ioc 0 T] 0) (𝓝 m₀.re) := by
  exact exists_tendsto_physicalCenterRate_of_local_lipschitz μ hE hPos hEq hR
    (lipschitzOnWith_spectralMeasureStieltjes_of_pole_bound μ E₀ R hB hPole)

end LevyProbe
