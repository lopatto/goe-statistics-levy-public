module

public import Gaussian.SchurWickCubic
public import Gaussian.SchurWickBilinearScaled

/-! The third Wick moment in the exact deformed Gaussian row variance. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- Scaling the independent real row gives the signed third centered
quadratic moment `8v^3` times the cubic trace. -/
theorem integral_cube_centeredGaussianRow_variance_eq_trace
    {J : Type*} [Fintype J] [DecidableEq J]
    (v : ℝ≥0) (A : Matrix J J ℂ) (hA : ∀ j k, A j k = A k j) :
    let μ := Measure.pi fun _ : J => gaussianReal 0 v
    let F (x : J → ℝ) := (realRowQuadraticForm A x-(v : ℂ)*A.trace)^3
    Integrable F μ ∧ (∫ x, F x ∂μ) = 8*(v : ℂ)^3*(A^3).trace := by
  intro μ F
  let ν := Measure.pi fun _ : J => gaussianReal 0 1
  let c := Real.sqrt (v : ℝ)
  let S (x : J → ℝ) (j : J) := c*x j
  have hc : c^2 = (v : ℝ) := Real.sq_sqrt v.2
  have hμ : MeasurePreserving S ν μ := by
    simpa only [S,ν,μ,hc,Real.toNNReal_coe] using (measurePreserving_scale_standardGaussianPi (J := J) c)
  have hF : Measurable F :=
    (measurable_centeredGaussianRowForm (fun _ => A) id (v : ℝ)
      (fun _ _ => measurable_const) (fun j => measurable_pi_apply j)).pow_const 3
  let U (x : J → ℝ) := (realRowQuadraticForm A x-A.trace)^3
  have hU : Integrable U ν ∧ (∫ x, U x ∂ν) = 8*(A^3).trace :=
    integral_cube_centeredGaussianRow_eq_trace A hA
  have hScale (x : J → ℝ) : realRowQuadraticForm A (S x) =
      ((c^2 : ℝ):ℂ)*realRowQuadraticForm A x := by
    simp only [S,realRowQuadraticForm,dotProduct,Matrix.mulVec,Complex.ofReal_pow,Complex.ofReal_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hEq (x : J → ℝ) : F (S x) = (v : ℂ)^3*U x := by
    simp only [F,hScale,hc,U]
    ring
  have hInt : Integrable (F ∘ S) ν :=
    (hU.1.const_mul ((v : ℂ)^3)).congr (ae_of_all _ fun x => (hEq x).symm)
  refine ⟨(hμ.integrable_comp hF.aestronglyMeasurable).1 hInt,?_⟩
  rw [← hμ.map_eq,integral_map hμ.measurable.aemeasurable hF.aestronglyMeasurable]
  simp_rw [hEq]
  rw [integral_const_mul,hU.2]
  ring

end LevyProbe
