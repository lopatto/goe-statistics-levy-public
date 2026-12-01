module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-! Andréief's finite determinant integration identity for real features. -/

@[expose] public section

noncomputable section

open Equiv Matrix MeasureTheory
open scoped BigOperators

namespace LevyProbe

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]

/-- Features evaluated at the independent variables, with variables indexing columns. -/
def evaluationMatrix (f : ι → X → ℝ) (x : ι → X) : Matrix ι ι ℝ :=
  Matrix.of fun i j => f i (x j)

private def permSignReal (σ : Perm ι) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)

private theorem permSignReal_mul_right (σ τ : Perm ι) :
    permSignReal σ * permSignReal (τ * σ) = permSignReal τ := by
  have h : permSignReal σ * permSignReal σ = 1 := by
    unfold permSignReal
    exact_mod_cast Int.units_coe_mul_self (Equiv.Perm.sign σ)
  have hm : permSignReal (τ * σ) = permSignReal τ * permSignReal σ := by
    simp [permSignReal, map_mul]
  rw [hm, mul_left_comm, h, mul_one]

omit [MeasurableSpace X] in
private theorem det_product_eq_perm_sum (f g : ι → X → ℝ) (x : ι → X) :
    (evaluationMatrix f x).det * (evaluationMatrix g x).det =
      ∑ σ : Perm ι, ∑ τ : Perm ι, permSignReal σ * permSignReal τ *
        ∏ i, f (σ i) (x i) * g (τ i) (x i) := by
  simp only [Matrix.det_apply', evaluationMatrix, Matrix.of_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.prod_mul_distrib]
  unfold permSignReal
  ring

/-- A product of two evaluation determinants is integrable provided the pair products are. -/
theorem integrable_det_evaluationMatrix_mul {μ : Measure X} [SigmaFinite μ]
    (f g : ι → X → ℝ) (hfg : ∀ i j, Integrable (fun x => f i x * g j x) μ) :
    Integrable (fun x : ι → X => (evaluationMatrix f x).det * (evaluationMatrix g x).det)
      (Measure.pi fun _ : ι => μ) := by
  simp_rw [det_product_eq_perm_sum]
  refine integrable_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => ?_))
  exact (Integrable.fintype_prod (fun i => hfg (σ i) (τ i))).const_mul _

/-- The integral of two evaluation determinants is the factorial times the determinant of
pairwise integrals. Each pair product has its integrability hypothesis stated explicitly. -/
theorem integral_det_evaluationMatrix_mul {μ : Measure X} [SigmaFinite μ]
    (f g : ι → X → ℝ) (hfg : ∀ i j, Integrable (fun x => f i x * g j x) μ) :
    (∫ x : ι → X, (evaluationMatrix f x).det * (evaluationMatrix g x).det
        ∂(Measure.pi fun _ : ι => μ)) =
      ((Fintype.card ι).factorial : ℝ) * (Matrix.of fun j i : ι => ∫ x, f i x * g j x ∂μ).det := by
  let B : Matrix ι ι ℝ := Matrix.of fun j i => ∫ x, f i x * g j x ∂μ
  change _ = ((Fintype.card ι).factorial : ℝ) * B.det
  have hterm (σ τ : Perm ι) : Integrable (fun x : ι → X => permSignReal σ * permSignReal τ *
      ∏ i, f (σ i) (x i) * g (τ i) (x i)) (Measure.pi fun _ : ι => μ) :=
    (Integrable.fintype_prod (fun i => hfg (σ i) (τ i))).const_mul _
  simp_rw [det_product_eq_perm_sum]
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => hterm σ τ))]
  have hInner (σ : Perm ι) : (∫ x : ι → X, ∑ τ : Perm ι, permSignReal σ * permSignReal τ *
      ∏ i, f (σ i) (x i) * g (τ i) (x i) ∂(Measure.pi fun _ : ι => μ)) =
      ∑ τ : Perm ι, permSignReal σ * permSignReal τ * ∏ i, B (τ i) (σ i) := by
    rw [integral_finsetSum _ (fun τ _ => hterm σ τ)]
    apply Finset.sum_congr rfl
    intro τ _
    rw [integral_const_mul]
    congr 1
    exact integral_fintype_prod_eq_prod (fun i x => f (σ i) x * g (τ i) x)
  simp_rw [hInner]
  have hrow (σ : Perm ι) : (∑ τ : Perm ι, permSignReal σ * permSignReal τ *
      ∏ i, B (τ i) (σ i)) = B.det := by
    rw [← Equiv.sum_comp (Equiv.mulRight σ) (fun τ : Perm ι =>
      permSignReal σ * permSignReal τ * ∏ i, B (τ i) (σ i))]
    change (∑ τ : Perm ι, permSignReal σ * permSignReal (τ * σ) * ∏ i, B ((τ * σ) i) (σ i)) = _
    simp only [Equiv.Perm.mul_apply, permSignReal_mul_right]
    have hprod (τ : Perm ι) : (∏ i, B (τ (σ i)) (σ i)) = ∏ i, B (τ i) i :=
      Equiv.prod_comp σ (fun i => B (τ i) i)
    simp_rw [hprod]
    rw [Matrix.det_apply']
    rfl
  change (∑ σ : Perm ι, ∑ τ : Perm ι, permSignReal σ * permSignReal τ *
    ∏ i, B (τ i) (σ i)) = _
  simp_rw [hrow]
  simp [Fintype.card_perm, nsmul_eq_mul]

/-- An evaluation determinant is integrable when each feature is integrable for every
coordinate measure. -/
theorem integrable_det_evaluationMatrix_pi {μ : ι → Measure X} [∀ i, SigmaFinite (μ i)]
    (f : ι → X → ℝ) (hf : ∀ i j, Integrable (f i) (μ j)) :
    Integrable (fun x : ι → X => (evaluationMatrix f x).det) (Measure.pi μ) := by
  simp_rw [Matrix.det_apply', evaluationMatrix, Matrix.of_apply]
  refine integrable_finsetSum _ (fun σ _ => ?_)
  exact (Integrable.fintype_prod (fun i => hf (σ i) i)).const_mul _

/-- Determinant integration over a product with potentially different coordinate measures. -/
theorem integral_det_evaluationMatrix_pi {μ : ι → Measure X} [∀ i, SigmaFinite (μ i)]
    (f : ι → X → ℝ) (hf : ∀ i j, Integrable (f i) (μ j)) :
    (∫ x : ι → X, (evaluationMatrix f x).det ∂(Measure.pi μ)) =
      (Matrix.of fun i j => ∫ t, f i t ∂(μ j)).det := by
  simp_rw [Matrix.det_apply', evaluationMatrix, Matrix.of_apply]
  have hterm (σ : Perm ι) : Integrable (fun x : ι → X => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, f (σ i) (x i))
      (Measure.pi μ) := (Integrable.fintype_prod (fun i => hf (σ i) i)).const_mul _
  rw [integral_finsetSum _ (fun σ _ => hterm σ)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_const_mul]
  congr 1
  exact integral_fintype_prod_eq_prod (fun i t => f (σ i) t)

end LevyProbe
