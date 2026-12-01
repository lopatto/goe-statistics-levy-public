module

public import Gaussian.DeformedShiftGaussianSemigroup
public import Gaussian.SchurFluctuationAveragingDiagonal

/-! The actual centered diagonal entry has the Gaussian absolute-moment
scale at every fixed positive integer order. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyProbe

/-- The exact marginal law of one actual diagonal displacement. -/
theorem map_gaussianFrom_diagonalIncrement {n : ℕ} (u : UpperEntries n) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin n) :
    (gaussianFrom u t).map (fun w => gaussianDiagonalIncrement u w i) =
      gaussianReal 0 (Real.toNNReal (2*t/(n : ℝ))) := by
  let s : ℝ≥0 := ⟨t,ht⟩
  let q := rowUpperIndex i i
  let g (x : ℝ) := x-u q
  let μ (j : UpperIndex n) := gaussianReal (u j) (upperGOEVariance s j)
  have hT : gaussianFrom u t = Measure.pi μ := gaussianFrom_eq_pi_gaussianReal u s
  have hq : q.val.1 = q.val.2 := by simp [q,rowUpperIndex]
  have hg : Measurable g := measurable_id.sub_const _
  have he := measurePreserving_eval μ q
  have hF : (fun w => gaussianDiagonalIncrement u w i) = g ∘ Function.eval q := by
    funext w
    rfl
  rw [hF,hT,← Measure.map_map hg he.measurable,he.map_eq]
  change (gaussianReal (u q) (upperGOEVariance s q)).map (·-u q) = _
  rw [gaussianReal_map_sub_const,sub_self]
  refine congrArg (gaussianReal 0) ?_
  apply NNReal.coe_injective
  rw [coe_upperGOEVariance,Real.coe_toNNReal _ (by positivity)]
  simp only [hq]
  change t*(2/(n : ℝ)) = 2*t/(n : ℝ)
  ring

/-- The exact kth absolute moment scales by the kth power of the real
Gaussian standard deviation, including zero variance time. -/
theorem integral_abs_pow_gaussianDiagonalIncrement {n : ℕ} (u : UpperEntries n)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin n) (k : ℕ) :
    (∫ w, |gaussianDiagonalIncrement u w i|^k ∂gaussianFrom u t) =
      (Real.sqrt (2*t/(n : ℝ)))^k*(∫ x : ℝ, |x|^k ∂gaussianReal 0 1) := by
  let σ := Real.sqrt (2*t/(n : ℝ))
  let v := Real.toNNReal (2*t/(n : ℝ))
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hμ := map_gaussianFrom_diagonalIncrement u ht i
  have hMeas : Measurable (fun w => gaussianDiagonalIncrement u w i) :=
    (measurable_pi_apply (rowUpperIndex i i)).sub_const _
  have hA : Measurable (fun x : ℝ => |x|^k) := continuous_id.abs.measurable.pow_const k
  rw [← integral_map hMeas.aemeasurable hA.aestronglyMeasurable,hμ]
  have hLaw : (gaussianReal 0 1).map (fun x => σ*x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    ext
    exact (Real.sq_sqrt (by positivity)).trans (Real.coe_toNNReal _ (by positivity)).symm
  have hScale : Measurable (fun x : ℝ => σ*x) := measurable_const.mul measurable_id
  change (∫ x, |x|^k ∂gaussianReal 0 v) = _
  rw [← hLaw,integral_map hScale.aemeasurable hA.aestronglyMeasurable]
  simp_rw [abs_mul,abs_of_nonneg hσ,mul_pow,integral_const_mul]
  rfl

end LevyProbe
