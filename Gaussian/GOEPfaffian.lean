module

public import Gaussian.GOEAndreief
public import Mathlib.Algebra.BigOperators.Fin

/-! Permutation Pfaffians and integration over independent pairs. -/

@[expose] public section

noncomputable section

open Equiv Matrix MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- Indices for an even number of coordinates, grouped into consecutive pairs. -/
abbrev GOEPairedIndex (k : ℕ) := Fin k × Fin 2

/-- The normalized permutation formula for the real Pfaffian. -/
def goePfaffian {k : ℕ} (A : Matrix (GOEPairedIndex k) (GOEPairedIndex k) ℝ) : ℝ :=
  ((2 : ℝ) ^ k * (k.factorial : ℝ))⁻¹ *
    ∑ σ : Perm (GOEPairedIndex k),
      ((σ.sign : ℤ) : ℝ) * ∏ i : Fin k, A (σ (i, 0)) (σ (i, 1))

variable {k : ℕ} {X Y : Type*}

/-- The evaluation matrix whose two columns in pair `i` evaluate at `a (x i)`
and `b (x i)`, respectively. -/
def goePairedEvaluation (f : GOEPairedIndex k → X → ℝ) (a b : Y → X) (x : Fin k → Y) :
    Matrix (GOEPairedIndex k) (GOEPairedIndex k) ℝ :=
  evaluationMatrix f (fun c => if c.2 = 0 then a (x c.1) else b (x c.1))

private theorem det_goePairedEvaluation_mul_prod (f : GOEPairedIndex k → X → ℝ)
    (a b : Y → X) (w : Y → ℝ) (x : Fin k → Y) :
    (goePairedEvaluation f a b x).det * (∏ i, w (x i)) =
      ∑ σ : Perm (GOEPairedIndex k), ((σ.sign : ℤ) : ℝ) *
        ∏ i : Fin k, f (σ (i, 0)) (a (x i)) * f (σ (i, 1)) (b (x i)) * w (x i) := by
  simp only [Matrix.det_apply', goePairedEvaluation, evaluationMatrix, Matrix.of_apply,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fintype.prod_prod_type, mul_assoc, ← Finset.prod_mul_distrib]
  simp [Fin.prod_univ_two]

variable [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]

/-- Integrability of the evaluation determinant times independent pair weights follows
from integrability of the weighted feature products on one pair. -/
theorem integrable_det_goePairedEvaluation_mul_prod (f : GOEPairedIndex k → X → ℝ)
    (a b : Y → X) (w : Y → ℝ)
    (hf : ∀ p q, Integrable (fun y => f p (a y) * f q (b y) * w y) μ) :
    Integrable (fun x : Fin k → Y => (goePairedEvaluation f a b x).det * (∏ i, w (x i)))
      (Measure.pi fun _ : Fin k => μ) := by
  simp_rw [det_goePairedEvaluation_mul_prod]
  refine integrable_finsetSum _ (fun σ _ => ?_)
  exact (Integrable.fintype_prod (fun i => hf (σ (i, 0)) (σ (i, 1)))).const_mul _

/-- De Bruijn's paired-product identity. Each input coordinate of the product measure
is a pair with weight `w`. The moments are those of the two evaluated features on
this pair. For a skew pair kernel they form a skew matrix. -/
theorem integral_det_goePairedEvaluation_mul_prod (f : GOEPairedIndex k → X → ℝ)
    (a b : Y → X) (w : Y → ℝ)
    (hf : ∀ p q, Integrable (fun y => f p (a y) * f q (b y) * w y) μ) :
    (∫ x : Fin k → Y, (goePairedEvaluation f a b x).det * (∏ i, w (x i))
      ∂(Measure.pi fun _ : Fin k => μ)) =
      ((2 : ℝ) ^ k * (k.factorial : ℝ)) *
        goePfaffian (Matrix.of fun p q => ∫ y, f p (a y) * f q (b y) * w y ∂μ) := by
  simp_rw [det_goePairedEvaluation_mul_prod]
  have hterm (σ : Perm (GOEPairedIndex k)) : Integrable
      (fun x : Fin k → Y => ((σ.sign : ℤ) : ℝ) *
        ∏ i : Fin k, f (σ (i, 0)) (a (x i)) * f (σ (i, 1)) (b (x i)) * w (x i))
      (Measure.pi fun _ : Fin k => μ) :=
    (Integrable.fintype_prod (fun i => hf (σ (i, 0)) (σ (i, 1)))).const_mul _
  have hnorm : ((2 : ℝ) ^ k * (k.factorial : ℝ)) ≠ 0 := by positivity
  rw [integral_finsetSum _ (fun σ _ => hterm σ), goePfaffian, ← mul_assoc,
    mul_inv_cancel₀ hnorm, one_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_const_mul]
  congr 1
  exact integral_fintype_prod_eq_prod (fun i y =>
    f (σ (i, 0)) (a y) * f (σ (i, 1)) (b y) * w y)

end LevyProbe
