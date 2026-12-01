module

public import Gaussian.GOEPfaffianCayley
public import Gaussian.GOEPfaffianIntegral

/-! Squared de Bruijn for an antisymmetric real pair kernel. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped Matrix

namespace LevyProbe

variable {k : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

/-- An antisymmetric pair kernel gives an antisymmetric matrix of moments.
Both coordinates may have atoms, since their exchange preserves the product measure. -/
theorem transpose_pairMoments_eq_neg (f : GOEPairedIndex k → X → ℝ) (w : X → X → ℝ)
    (hw : ∀ x y, w y x = -w x y) :
    (Matrix.of fun p q => ∫ y : X × X, f p y.1 * f q y.2 * w y.1 y.2 ∂(μ.prod μ))ᵀ =
      -(Matrix.of fun p q => ∫ y : X × X, f p y.1 * f q y.2 * w y.1 y.2 ∂(μ.prod μ)) := by
  ext p q
  simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
  let e := MeasurableEquiv.prodComm (α := X) (β := X)
  have he : MeasurePreserving e (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  rw [← he.integral_comp' (fun y : X × X => f q y.1 * f p y.2 * w y.1 y.2)]
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  change f q y.2 * f p y.1 * w y.2 y.1 = -(f p y.1 * f q y.2 * w y.1 y.2)
  rw [hw]
  ring

/-- The square of the full even-coordinate integral is the factorial squared
times the determinant of the skew moments. -/
theorem sq_integral_det_evaluationMatrix_mul_goePfaffian
    (f : GOEPairedIndex k → X → ℝ) (w : X → X → ℝ)
    (hw : ∀ x y, w y x = -w x y)
    (hf : ∀ p q, Integrable (fun y : X × X => f p y.1 * f q y.2 * w y.1 y.2) (μ.prod μ)) :
    (∫ x : GOEPairedIndex k → X, (evaluationMatrix f x).det *
      goePfaffian (Matrix.of fun i j => w (x i) (x j)) ∂(Measure.pi fun _ => μ)) ^ 2 =
      ((Fintype.card (GOEPairedIndex k)).factorial : ℝ) ^ 2 *
        (Matrix.of fun p q => ∫ y : X × X, f p y.1 * f q y.2 * w y.1 y.2 ∂(μ.prod μ)).det := by
  rw [integral_det_evaluationMatrix_mul_goePfaffian f w hf, mul_pow, goePfaffian_sq_eq_det]
  exact transpose_pairMoments_eq_neg f w hw

end LevyProbe
