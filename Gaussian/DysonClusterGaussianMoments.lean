module

public import Gaussian.GOEDysonCoefficients
public import Mathlib.Probability.Independence.Integration

/-! Exact conditional coordinate moments for a joint finite Brownian increment. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {P : Measure Ω} {X : Ω → ι → ℝ} {v : ℝ≥0}

theorem hasLaw_centeredGaussianVec_eval
    (hX : HasLaw X (Measure.pi fun _ : ι => gaussianReal 0 v) P) (i : ι) :
    HasLaw (fun w => X w i) (gaussianReal 0 v) P :=
  (measurePreserving_eval (fun _ : ι => gaussianReal 0 v) i).hasLaw.comp hX

theorem integral_centeredGaussianVec_covariance [DecidableEq ι]
    (hX : HasLaw X (Measure.pi fun _ : ι => gaussianReal 0 v) P) (i j : ι) :
    (∫ w, X w i * X w j ∂P) = if i=j then (v:ℝ) else 0 := by
  let ν (k : ι) := gaussianReal 0 v
  have hMeas : Measurable (fun x : ι → ℝ => x i*x j) :=
    (measurable_pi_apply i).mul (measurable_pi_apply j)
  have hLaw : (∫ w, X w i*X w j ∂P) =
      ∫ x : ι → ℝ, x i*x j ∂Measure.pi ν := hX.integral_comp hMeas.aestronglyMeasurable
  rw [hLaw]
  by_cases h : i=j
  · subst j
    simp only [ite_true,← sq]
    exact ((measurePreserving_eval ν i).hasLaw.integral_comp
      ((continuous_id.pow 2).aestronglyMeasurable)).trans (integral_sq_gaussianReal_zero_mean v)
  · rw [ite_eq_right h]
    have hI : iIndepFun (fun k (x : ι → ℝ) => x k) (Measure.pi ν) :=
      iIndepFun_pi (X := fun _ : ι => id) (fun _ => aemeasurable_id)
    have hm (k : ι) : ∫ x : ι → ℝ, x k ∂Measure.pi ν = 0 :=
      ((measurePreserving_eval ν k).hasLaw.integral_comp measurable_id.aestronglyMeasurable).trans
        integral_id_gaussianReal
    rw [(hI.indepFun h).integral_fun_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable,
      hm i,zero_mul]

/-- The conditional off-diagonal second-order term also cancels, using
independence of the whole increment vector from the predictable coefficient. -/
theorem integral_predictable_mul_centeredGaussianVec_covariance_eq_zero [DecidableEq ι]
    (hX : HasLaw X (Measure.pi fun _ : ι => gaussianReal 0 v) P)
    {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y P) (hInd : IndepFun Y X P) (i j : ι) :
    (∫ w, Y w*(X w i*X w j-(if i=j then (v:ℝ) else 0)) ∂P) = 0 := by
  let V := if i=j then (v:ℝ) else 0
  let Z (x : ι → ℝ) := x i*x j-V
  have hZ : Measurable Z :=
    ((measurable_pi_apply i).mul (measurable_pi_apply j)).sub measurable_const
  have hZX : AEStronglyMeasurable (Z ∘ X) P := (hZ.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
  have hI : IndepFun Y (Z ∘ X) P := by
    simpa only [Function.id_comp] using hInd.comp measurable_id hZ
  let _ : IsProbabilityMeasure P := (hasLaw_centeredGaussianVec_eval hX i).isProbabilityMeasure
  have hLp (k : ι) : MemLp (fun w => X w k) 2 P :=
    (hasLaw_centeredGaussianVec_eval hX k).memLp (memLp_id_gaussianReal 2)
  have hMul : Integrable (fun w => X w i*X w j) P :=
    (hLp i).integrable_mul (hLp j)
  have hMean : ∫ w, (Z ∘ X) w ∂P = 0 := by
    change (∫ w, X w i*X w j-V ∂P) = 0
    rw [integral_sub hMul (integrable_const V),integral_centeredGaussianVec_covariance hX]
    simp [V]
  change (∫ w, Y w*(Z ∘ X) w ∂P) = 0
  rw [hI.integral_fun_mul_eq_mul_integral hY hZX,hMean,mul_zero]

/-- Integrating a finite predictable quadratic test against a fresh Gaussian
increment retains exactly its diagonal covariance term. -/
theorem integral_sum_predictable_centeredGaussianVec_covariance_eq_zero [DecidableEq ι]
    {S : Type*} [MeasurableSpace S] {Z : Ω → S}
    (hX : HasLaw X (Measure.pi fun _ : ι => gaussianReal 0 v) P)
    (hInd : IndepFun Z X P)
    (A : ι → ι → S → ℝ) (hA : ∀ i j, Measurable (A i j))
    (hAInt : ∀ i j, Integrable (A i j ∘ Z) P) :
    (∫ w, ∑ i, ∑ j, A i j (Z w)*(X w i*X w j-(if i=j then (v:ℝ) else 0)) ∂P) = 0 := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let F (i j : ι) (y : ι → ℝ) := y i*y j-(if i=j then (v:ℝ) else 0)
  have hF (i j : ι) : Measurable (F i j) :=
    ((measurable_pi_apply i).mul (measurable_pi_apply j)).sub measurable_const
  have hX₂ (i : ι) : MemLp (fun w => X w i) 2 P :=
    (hasLaw_centeredGaussianVec_eval hX i).memLp (memLp_id_gaussianReal 2)
  have hInt (i j : ι) : Integrable (fun w => A i j (Z w)*F i j (X w)) P := by
    have hFInt : Integrable (F i j ∘ X) P :=
      ((hX₂ i).integrable_mul (hX₂ j)).sub (integrable_const _)
    exact (hInd.comp (hA i j) (hF i j)).integrable_mul (hAInt i j) hFInt
  change (∫ w, ∑ i, ∑ j, A i j (Z w)*F i j (X w) ∂P) = 0
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hInt i j)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hInt i j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  exact integral_predictable_mul_centeredGaussianVec_covariance_eq_zero hX
    (hAInt i j).aestronglyMeasurable (by
      simpa only [Function.id_comp] using (hInd.comp (hA i j) measurable_id)) i j

end LevyProbe
