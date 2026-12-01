module

public import Gaussian.SchurWickBilinear
public import Gaussian.SchurGaussianRowScaling

/-! Bilinear Gaussian contractions in the variance of the actual row coordinates. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

theorem measurable_centeredGaussianRowForm {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (A : Ω → Matrix J J ℂ) (r : Ω → J → ℝ) (a : ℝ)
    (hA : ∀ j k, Measurable (fun x => A x j k)) (hr : ∀ j, Measurable (fun x => r x j)) :
    Measurable (fun x => realRowQuadraticForm (A x) (r x) - (a : ℂ)*(A x).trace) := by
  have hm (j : J) : Measurable (fun x => (r x j : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hr j)
  have hT : Measurable (fun x => (A x).trace) := by
    unfold Matrix.trace Matrix.diag
    exact Finset.measurable_fun_sum _ fun j _ => hA j j
  have hQ : Measurable (fun x => realRowQuadraticForm (A x) (r x)) := by
    unfold realRowQuadraticForm dotProduct Matrix.mulVec
    exact Finset.measurable_fun_sum _ fun j _ => (hm j).mul
      (Finset.measurable_fun_sum _ fun k _ => (hA j k).mul (hm k))
  exact hQ.sub (hT.const_mul _)

private theorem realRowQuadraticForm_scale {J : Type*} [Fintype J]
    (A : Matrix J J ℂ) (c : ℝ) (r : J → ℝ) :
    realRowQuadraticForm A (fun j => c*r j) = ((c^2 : ℝ) : ℂ)*realRowQuadraticForm A r := by
  simp only [realRowQuadraticForm,dotProduct,Matrix.mulVec,Complex.ofReal_pow,Complex.ofReal_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- A row of independent real Gaussians with variance v contracts two centered
quadratic responses into `2v^2 Tr(AB)`. -/
theorem integral_mul_centeredGaussianRow_variance_eq_trace {J : Type*} [Fintype J] [DecidableEq J]
    (v : ℝ≥0) (A B : Matrix J J ℂ) (hA : ∀ j k, A j k = A k j) (hB : ∀ j k, B j k = B k j) :
    let μ := Measure.pi fun _ : J => gaussianReal 0 v
    let F (x : J → ℝ) := (realRowQuadraticForm A x - (v : ℂ)*A.trace) *
      (realRowQuadraticForm B x - (v : ℂ)*B.trace)
    Integrable F μ ∧ (∫ x, F x ∂μ) = 2*(v : ℂ)^2*(A*B).trace := by
  intro μ F
  let ν := Measure.pi fun _ : J => gaussianReal 0 1
  let c := Real.sqrt (v : ℝ)
  let S (x : J → ℝ) (j : J) := c*x j
  have hc : c^2 = (v : ℝ) := Real.sq_sqrt v.2
  have hμ : MeasurePreserving S ν μ := by
    simpa only [S,ν,μ,hc,Real.toNNReal_coe] using (measurePreserving_scale_standardGaussianPi (J := J) c)
  have hMeas (M : Matrix J J ℂ) : Measurable (fun x : J → ℝ =>
      realRowQuadraticForm M x - (v : ℂ)*M.trace) :=
    measurable_centeredGaussianRowForm (fun _ => M) id (v : ℝ) (fun _ _ => measurable_const)
      (fun j => measurable_pi_apply j)
  have hF : Measurable F := (hMeas A).mul (hMeas B)
  let U (x : J → ℝ) := (realRowQuadraticForm A x-A.trace)*(realRowQuadraticForm B x-B.trace)
  have hU : Integrable U ν ∧ (∫ x, U x ∂ν) = 2*(A*B).trace :=
    integral_mul_centeredGaussianRow_eq_trace A B hA hB
  have hEq (x : J → ℝ) : F (S x) = (v : ℂ)^2*U x := by
    change (realRowQuadraticForm A (fun j => c*x j) - (v : ℂ)*A.trace) *
      (realRowQuadraticForm B (fun j => c*x j) - (v : ℂ)*B.trace) = (v : ℂ)^2*U x
    rw [realRowQuadraticForm_scale,realRowQuadraticForm_scale,hc]
    dsimp only [U]
    ring
  have hFpull : Integrable (F ∘ S) ν :=
    (hU.1.const_mul ((v : ℂ)^2)).congr (ae_of_all _ fun x => (hEq x).symm)
  refine ⟨(hμ.integrable_comp hF.aestronglyMeasurable).1 hFpull,?_⟩
  rw [← hμ.map_eq, integral_map hμ.measurable.aemeasurable hF.aestronglyMeasurable]
  simp_rw [hEq]
  rw [integral_const_mul, hU.2]
  ring

end LevyProbe
