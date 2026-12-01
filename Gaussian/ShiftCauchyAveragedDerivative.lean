module

public import Gaussian.ShiftCauchyCircleSecondMoment
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A uniform expected boundary square estimate transfers through the
Cauchy derivative formula without a spectral union bound. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Real Set
open scoped ENNReal Interval

namespace LevyProbe

/-- The norm-squared estimate for the derivative of a random holomorphic
function follows by Cauchy's formula and a genuine product-measure swap. -/
theorem integral_norm_deriv_sq_le_of_circle_moment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z : ℂ} {R : ℝ} (hR : 0 < R) {F : Ω → ℂ → ℂ}
    (hF : ∀ ω, DiffContOnCl ℂ (F ω) (ball z R))
    (hM : Measurable (fun p : Ω × ℝ => F p.1 (circleMap z R p.2)))
    {K B : ℝ}
    (hB : ∀ ω, ∀ w ∈ sphere z R, ‖F ω w‖ ≤ K)
    (hMoment : ∀ w ∈ sphere z R, (∫ ω, ‖F ω w‖^2 ∂μ) ≤ B) :
    (∫ ω, ‖deriv (F ω) z‖^2 ∂μ) ≤ B/R^2 := by
  let L := 2*Real.pi
  let ν : Measure ℝ := volume.restrict (Ioc 0 L)
  let G (ω : Ω) (θ : ℝ) := ‖F ω (circleMap z R θ)‖^2
  let c := (L*R^2)⁻¹
  have hL : 0 < L := two_pi_pos
  have hc : 0 ≤ c := by unfold c; positivity
  have hν : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc _ _
  let _ := hν
  have hGm : Measurable (uncurry G) := hM.norm.pow_const 2
  have hGi : Integrable (uncurry G) (μ.prod ν) :=
    (integrable_const (K^2)).mono' hGm.aestronglyMeasurable
      (ae_of_all _ fun p => by
        change ‖‖F p.1 (circleMap z R p.2)‖^2‖ ≤ _
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB p.1 _ (circleMap_mem_sphere z hR.le p.2)) 2)
  have hPt (ω : Ω) : ‖deriv (F ω) z‖^2 ≤ c*(∫ θ, G ω θ ∂ν) := by
    refine (norm_deriv_sq_le_circleAverage_norm_sq hR (hF ω)).trans_eq ?_
    unfold circleAverage c
    rw [intervalIntegral.integral_of_le hL.le,smul_eq_mul]
    change L⁻¹*(∫ θ, G ω θ ∂ν)/R^2 = (L*R^2)⁻¹*(∫ θ, G ω θ ∂ν)
    rw [mul_inv_rev]
    ring
  have hBt (θ : ℝ) : (∫ ω, G ω θ ∂μ) ≤ B := hMoment _ (circleMap_mem_sphere z hR.le θ)
  have hνL : ν.real univ = L := by
    simp [ν,Measure.real_def,Real.volume_Ioc,ENNReal.toReal_ofReal hL.le]
  calc
    _ ≤ ∫ ω, c*(∫ θ, G ω θ ∂ν) ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (hGi.integral_prod_left.const_mul c) (ae_of_all _ hPt)
    _ = c*(∫ θ, ∫ ω, G ω θ ∂μ ∂ν) := by
      rw [integral_const_mul,integral_integral_swap hGi]
    _ ≤ c*(∫ (_ : ℝ), B ∂ν) :=
      mul_le_mul_of_nonneg_left (integral_mono hGi.integral_prod_right (integrable_const _) hBt) hc
    _ = _ := by
      rw [integral_const,hνL,smul_eq_mul]
      unfold c
      field_simp [hL.ne',hR.ne']

end LevyProbe
