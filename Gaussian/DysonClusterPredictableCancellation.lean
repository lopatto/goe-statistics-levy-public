module

public import Gaussian.DysonClusterPredictableMoments
import Mathlib.Tactic.Ring

/-! The three centered Gaussian terms of the predictable cluster expansion. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

variable {Ω S ι : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Fintype ι]
  {P : Measure Ω} {B : Ω → ι → ℝ} {v : ℝ≥0} {Z : Ω → S}

private theorem integrable_predictable_gaussian_product
    (hB : HasLaw B (Measure.pi fun _ : ι => gaussianReal 0 v) P)
    (hInd : IndepFun Z B P) {c : S → ℝ} (hc : Measurable c)
    (hcI : Integrable (c ∘ Z) P) (i j : ι) (m : ℝ) :
    Integrable (fun w => c (Z w)*(B w i*B w j-m)) P := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let F (x : ι → ℝ) : ℝ := x i*x j-m
  have hF : Measurable F := ((measurable_pi_apply i).mul (measurable_pi_apply j)).sub measurable_const
  have hLp (k : ι) : MemLp (fun w => B w k) 2 P :=
    (hasLaw_centeredGaussianVec_eval hB k).memLp (memLp_id_gaussianReal 2)
  have hBInt : Integrable (F ∘ B) P := ((hLp i).integrable_mul (hLp j)).sub (integrable_const m)
  exact (hInd.comp hc hF).integrable_mul hcI hBInt

/-- The centered predictable increment has mean zero after retaining its
linear, radial trace and quadratic-variation contributions. -/
theorem integrable_integral_predictable_dysonCluster_noise [Nonempty ι] [DecidableEq ι]
    (hB : HasLaw B (Measure.pi fun _ : ι => gaussianReal 0 v) P)
    (hInd : IndepFun Z B P) (a : S → ι → ℝ) (U V : S → ℝ)
    (hu : Measurable U) (ha : ∀ i, Measurable (fun s => a s i)) (hv : Measurable V)
    (hUInt : Integrable (U ∘ Z) P)
    (hLinearInt : ∀ i, Integrable (fun w => U (Z w)*a (Z w) i) P)
    (hSquareInt : ∀ i j, Integrable (fun w => V (Z w)*(a (Z w) i*a (Z w) j)) P) :
    let L (w : Ω) := ∑ i, a (Z w) i*B w i
    let J (w : Ω) := U (Z w)*L w+
      U (Z w)*(dysonClusterRadiusSq (B w)-(Fintype.card ι-1:ℝ)*(v:ℝ))+
      V (Z w)*(L w^2-(v:ℝ)*(∑ i, (a (Z w) i)^2))
    Integrable J P ∧ (∫ w, J w ∂P) = 0 := by
  intro L J
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let J₁ (w : Ω) := U (Z w)*L w
  let J₂ (w : Ω) := U (Z w)*(dysonClusterRadiusSq (B w)-(Fintype.card ι-1:ℝ)*(v:ℝ))
  let J₃ (w : Ω) := V (Z w)*(L w^2-(v:ℝ)*(∑ i, (a (Z w) i)^2))
  let C (i j : ι) : ℝ := (if i=j then 1 else 0)-(Fintype.card ι:ℝ)⁻¹
  let Q (i j : ι) (w : Ω) : ℝ := B w i*B w j-(if i=j then (v:ℝ) else 0)
  have hLin (w : Ω) : J₁ w = ∑ i, (U (Z w)*a (Z w) i)*B w i := by
    unfold J₁ L
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc ..).symm
  have hRad (w : Ω) : J₂ w = ∑ i, ∑ j, (U (Z w)*C i j)*Q i j w := by
    unfold J₂
    rw [dysonClusterRadiusSq_sub_variance_eq_covariance_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc ..).symm
  have hSq (w : Ω) : J₃ w = ∑ i, ∑ j, (V (Z w)*(a (Z w) i*a (Z w) j))*Q i j w := by
    unfold J₃ L
    rw [sq_sum_mul_sub_variance_eq_covariance_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold Q; ring
  have hI₁ : Integrable J₁ P := by
    rw [funext hLin]
    apply integrable_finsetSum
    intro i _
    exact (hInd.comp (hu.mul (ha i)) (measurable_pi_apply i)).integrable_mul (hLinearInt i)
      (((hasLaw_centeredGaussianVec_eval hB i).memLp (memLp_id_gaussianReal 2)).integrable (by norm_num))
  have hI₂ : Integrable J₂ P := by
    rw [funext hRad]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    exact integrable_predictable_gaussian_product hB hInd (hu.mul measurable_const)
      (hUInt.mul_const (C i j)) i j _
  have hI₃ : Integrable J₃ P := by
    rw [funext hSq]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    exact integrable_predictable_gaussian_product hB hInd (hv.mul ((ha i).mul (ha j)))
      (hSquareInt i j) i j _
  have hZ₁ : (∫ w, J₁ w ∂P) = 0 := by
    simp_rw [hLin]
    exact integral_predictable_gaussianVec_linear_eq_zero hB hInd (fun i s => U s*a s i)
      (fun i => hu.mul (ha i)) hLinearInt
  have hZ₂ : (∫ w, J₂ w ∂P) = 0 :=
    integral_predictable_gaussianVec_radius_centered_eq_zero hB hInd U hu hUInt
  have hZ₃ : (∫ w, J₃ w ∂P) = 0 :=
    integral_predictable_gaussianVec_linear_square_centered_eq_zero hB hInd a V
      (fun i j => hv.mul ((ha i).mul (ha j))) hSquareInt
  refine ⟨(hI₁.add hI₂).add hI₃,?_⟩
  change (∫ w, (J₁ + J₂) w + J₃ w ∂P) = 0
  rw [integral_add (hI₁.add hI₂) hI₃,integral_add' hI₁ hI₂,hZ₁,hZ₂,hZ₃]
  simp

end LevyProbe
