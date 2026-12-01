module

public import Gaussian.DysonClusterGaussianMoments
public import Gaussian.DysonClusterCovarianceAlgebra
import Mathlib.Tactic.Ring

/-! Conditional moments of the linear and quadratic noise in a cluster radius step. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

variable {Ω S ι : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Fintype ι]
  {P : Measure Ω} {X : Ω → ι → ℝ} {v : ℝ≥0} {Z : Ω → S}

theorem integral_predictable_gaussianVec_linear_eq_zero
    (hX : HasLaw X (Measure.pi fun _ : ι => gaussianReal 0 v) P)
    (hInd : IndepFun Z X P)
    (a : ι → S → ℝ) (ha : ∀ i, Measurable (a i))
    (haInt : ∀ i, Integrable (a i ∘ Z) P) :
    (∫ w, ∑ i, a i (Z w)*X w i ∂P) = 0 := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hLaw (i : ι) := hasLaw_centeredGaussianVec_eval hX i
  have hI (i : ι) : IndepFun (a i ∘ Z) (fun w => X w i) P :=
    hInd.comp (ha i) (measurable_pi_apply i)
  have hX₂ (i : ι) : MemLp (fun w => X w i) 2 P :=
    (hLaw i).memLp (memLp_id_gaussianReal 2)
  have hInt (i : ι) : Integrable (fun w => a i (Z w)*X w i) P :=
    (hI i).integrable_mul (haInt i) ((hX₂ i).integrable (by norm_num))
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hMean : ∫ w, X w i ∂P = 0 :=
    ((hLaw i).integral_comp measurable_id.aestronglyMeasurable).trans integral_id_gaussianReal
  exact ((hI i).integral_fun_mul_eq_mul_integral (haInt i).aestronglyMeasurable
    (hX₂ i).aestronglyMeasurable).trans (by rw [hMean,mul_zero])

/-- A predictable factor times the squared linear noise has exactly the
diagonal variance, even when its coefficients depend on the whole past. -/
theorem integral_predictable_gaussianVec_linear_square_centered_eq_zero [DecidableEq ι]
    (hX : HasLaw X (Measure.pi fun _ : ι => gaussianReal 0 v) P)
    (hInd : IndepFun Z X P) (a : S → ι → ℝ) (H : S → ℝ)
    (hMeas : ∀ i j, Measurable (fun s => H s*(a s i*a s j)))
    (hInt : ∀ i j, Integrable (fun w => H (Z w)*(a (Z w) i*a (Z w) j)) P) :
    (∫ w, H (Z w)*((∑ i, a (Z w) i*X w i)^2-(v:ℝ)*(∑ i, (a (Z w) i)^2)) ∂P) = 0 := by
  have h := integral_sum_predictable_centeredGaussianVec_covariance_eq_zero hX hInd
    (fun i j s => H s*(a s i*a s j)) hMeas hInt
  refine Eq.trans ?_ h
  apply integral_congr_ae
  refine ae_of_all P fun w => ?_
  dsimp only
  rw [sq_sum_mul_sub_variance_eq_covariance_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The centered radius of a fresh cluster increment has the covariance
trace of the orthogonal projection off the constant vector. -/
theorem integral_predictable_gaussianVec_radius_centered_eq_zero [Nonempty ι] [DecidableEq ι]
    (hX : HasLaw X (Measure.pi fun _ : ι => gaussianReal 0 v) P)
    (hInd : IndepFun Z X P) (H : S → ℝ) (hH : Measurable H) (hInt : Integrable (H ∘ Z) P) :
    (∫ w, H (Z w)*(dysonClusterRadiusSq (X w) -
      (Fintype.card ι-1:ℝ)*(v:ℝ)) ∂P) = 0 := by
  let C (i j : ι) : ℝ := (if i=j then 1 else 0)-(Fintype.card ι:ℝ)⁻¹
  have h := integral_sum_predictable_centeredGaussianVec_covariance_eq_zero hX hInd
    (fun i j s => H s*C i j) (fun i j => hH.mul measurable_const)
    (fun i j => hInt.mul_const (C i j))
  refine Eq.trans ?_ h
  apply integral_congr_ae
  refine ae_of_all P fun w => ?_
  dsimp only
  rw [dysonClusterRadiusSq_sub_variance_eq_covariance_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [C,mul_assoc]

end LevyProbe
