module

public import Comparison.Poisson
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The Poisson approximate identity at a moving real energy. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace LevyProbe

private theorem poissonKernel_at_affineCoordinate {η : ℝ} (hη : 0 < η) (a u : ℝ) :
    η*poissonKernel η (a-(a+η*u)) = cauchyPDFReal 0 1 u := by
  have he : (a-(a+η*u))^2+η^2 = η^2*(u^2+1) := by ring
  rw [poissonKernel,he,cauchyPDFReal_def]
  norm_num
  field_simp [hη.ne',Real.pi_pos.ne',show u^2+1 ≠ 0 by positivity]

private theorem integral_poissonKernel_affine_pullback {η : ℝ} (hη : 0 < η) (a : ℝ)
    (f : ℝ → ℝ) :
    (∫ x, poissonKernel η (a-x)*f x) =
      ∫ u, cauchyPDFReal 0 1 u*f (a+η*u) := by
  let g (x : ℝ) := poissonKernel η (a-x)*f x
  have hchange : (∫ u, g (a+η*u)) = η⁻¹*∫ x, g x := by
    simpa only [abs_of_pos (inv_pos.mpr hη),smul_eq_mul,integral_add_left_eq_self g a] using
      (Measure.integral_comp_mul_left (fun x => g (a+x)) η)
  calc
    _ = η*(∫ u, g (a+η*u)) := by
      change (∫ x, g x) = _
      rw [hchange]
      field_simp [hη.ne']
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      change η*(poissonKernel η (a-(a+η*u))*f (a+η*u)) = _
      rw [← mul_assoc,poissonKernel_at_affineCoordinate hη]

/-- The Poisson approximate identity converges along any moving centers
approaching a point of continuity of a bounded, measurable test. -/
theorem tendsto_integral_poissonKernel_mul_along {Y : Type*} {l : Filter Y}
    [l.IsCountablyGenerated] {f : ℝ → ℝ} (hF : Measurable f) {C a₀ : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) (hf : ContinuousAt f a₀)
    {a η : Y → ℝ} (hA : Tendsto a l (𝓝 a₀)) (hEta : Tendsto η l (𝓝 0))
    (hEta₀ : ∀ᶠ y in l, 0 < η y) :
    Tendsto (fun y => ∫ x, poissonKernel (η y) (a y-x)*f x) l (𝓝 (f a₀)) := by
  let p := cauchyPDFReal 0 1
  have hpMass : (∫ u, p u) = 1 := integral_cauchyPDFReal_eq_one 0 one_ne_zero
  have hpI : Integrable p := Integrable.of_integral_ne_zero (by rw [hpMass]; exact one_ne_zero)
  have hpM : Measurable p := by
    dsimp only [p]
    rw [show cauchyPDFReal 0 1 = fun u => Real.pi⁻¹*(u^2+1)⁻¹ by
      funext u; simp [cauchyPDFReal_def]]
    fun_prop
  have hp₀ (u : ℝ) : 0 ≤ p u := by
    dsimp only [p]
    rw [cauchyPDFReal_def]
    positivity
  have hL := tendsto_integral_filter_of_dominated_convergence
    (l := l) (μ := volume)
    (F := fun y u => p u*f (a y+η y*u)) (f := fun u => p u*f a₀)
    (fun u => C*p u)
    (Eventually.of_forall fun y => (hpM.mul (hF.comp (by fun_prop))).aestronglyMeasurable)
    (Eventually.of_forall fun y => ae_of_all _ fun u => by
      rw [norm_mul,Real.norm_of_nonneg (hp₀ u),mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC _) (hp₀ u))
    (hpI.const_mul C)
    (ae_of_all _ fun u => by
      have hArg : Tendsto (fun y => a y+η y*u) l (𝓝 a₀) := by
        simpa only [zero_mul,add_zero] using hA.add (hEta.mul_const u)
      exact tendsto_const_nhds.mul (hf.tendsto.comp hArg))
  rw [integral_mul_const,hpMass,one_mul] at hL
  exact hL.congr' (hEta₀.mono fun y hy => (integral_poissonKernel_affine_pullback hy (a y) f).symm)

end LevyProbe
