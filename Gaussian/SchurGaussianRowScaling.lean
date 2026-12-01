module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Scaling independent standard real Gaussian row coordinates. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace LevyProbe

theorem measurePreserving_scale_standardGaussian (c : ℝ) :
    MeasurePreserving (fun z : ℝ => c*z) (gaussianReal 0 1) (gaussianReal 0 (Real.toNNReal (c^2))) := by
  refine ⟨by fun_prop,?_⟩
  change (gaussianReal 0 1).map (c * ·) = _
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg c)).symm

theorem measurePreserving_scale_standardGaussianPi {J : Type*} [Fintype J] (c : ℝ) :
    MeasurePreserving (fun (v : J → ℝ) j => c*v j) (Measure.pi fun _ : J => gaussianReal 0 1)
      (Measure.pi fun _ : J => gaussianReal 0 (Real.toNNReal (c^2))) := by
  have hCoord (_ : J) : Measurable (fun z : ℝ => c*z) := (measurePreserving_scale_standardGaussian c).measurable
  refine ⟨by exact .of_eval (fun j => (hCoord j).comp (measurable_pi_apply j)),?_⟩
  let _ : ∀ j : J, IsProbabilityMeasure ((gaussianReal 0 1).map (fun z : ℝ => c*z)) := fun j =>
    Measure.isProbabilityMeasure_map_iff (hCoord j).aemeasurable |>.2 inferInstance
  rw [Measure.pi_map_pi fun j => (hCoord j).aemeasurable]
  simp_rw [(measurePreserving_scale_standardGaussian c).map_eq]

end LevyProbe
