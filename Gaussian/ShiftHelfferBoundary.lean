module

public import Comparison.Poisson
import Gaussian.PoissonApproxIdentityMovingEnergy
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Scalar boundary limits for the almost-analytic resolvent representation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace LevyProbe

/-- The normalized scalar Poisson integral tends to a bounded continuous
test function at every point. -/
theorem tendsto_integral_poissonKernel_mul {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (a : ℝ) :
    Tendsto (fun h : ℝ => ∫ x, poissonKernel h (a - x) * f x) (𝓝[>] (0 : ℝ)) (𝓝 (f a)) := by
  exact tendsto_integral_poissonKernel_mul_along hf.measurable hC hf.continuousAt
    tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))

private theorem abs_regularized_conjugateKernel_le_one (a x h : ℝ) :
    |h * (a - x) / ((a - x)^2 + h^2)| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (a - x)^2 + h^2)]
  by_cases hd : (a - x)^2 + h^2 = 0
  · simp [hd]
  · apply (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hd))).2
    rw [one_mul]
    apply abs_le.mpr
    constructor <;> nlinarith only [sq_nonneg (h + (a - x)), sq_nonneg (h - (a - x)),
      sq_nonneg h, sq_nonneg (a - x)]

/-- The first derivative term of the almost-analytic extension vanishes at the
real boundary. The conjugate Poisson kernel is multiplied by its height. -/
theorem tendsto_integral_regularized_conjugateKernel_mul {g : ℝ → ℝ} (hg : Measurable g)
    (hgI : Integrable g) (a : ℝ) :
    Tendsto (fun h : ℝ => ∫ x, (h * (a - x) / ((a - x)^2 + h^2)) * g x) (𝓝 0) (𝓝 0) := by
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝 (0 : ℝ)) (μ := volume)
    (F := fun h x => (h * (a - x) / ((a - x)^2 + h^2)) * g x) (f := fun _ => (0 : ℝ))
    (fun x => ‖g x‖)
    (Eventually.of_forall fun h => ((show Measurable (fun x : ℝ => h * (a - x) /
      ((a - x)^2 + h^2)) by fun_prop).mul hg).aestronglyMeasurable)
    (Eventually.of_forall fun h => ae_of_all _ fun x => by
      have hb := mul_le_mul_of_nonneg_right
        (abs_regularized_conjugateKernel_le_one a x h) (norm_nonneg (g x))
      simpa only [norm_mul, Real.norm_eq_abs (h * (a - x) / ((a - x)^2 + h^2)), one_mul] using hb)
    hgI.norm
    (ae_of_all _ fun x => by
      by_cases hx : a = x
      · subst x
        simp
      · have hc : ContinuousAt (fun h : ℝ => (h * (a - x) / ((a - x)^2 + h^2)) * g x) 0 := by
          refine (ContinuousAt.div (by fun_prop) (by fun_prop) ?_).mul continuousAt_const
          simp [sub_ne_zero.mpr hx]
        simpa using hc.tendsto)
  simpa only [integral_zero] using hlim

end LevyProbe
