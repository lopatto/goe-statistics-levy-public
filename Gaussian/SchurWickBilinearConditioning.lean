module

public import Gaussian.DeformedShiftCavityProduct
public import Gaussian.SchurWickBilinearScaled
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact nonconjugated Gaussian contractions conditional on the complementary minor. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- The boundedness or integrability of a tilt is needed only for the tested
product. Under any measurable complementary-minor tilt, the bilinear Wick
contraction is `2(t/n)^2` times the product trace of the minor coefficients. -/
theorem integral_mul_gaussianMinorRowCentered_product_eq_trace
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t)
    (A B : UpperEntries n → Matrix {j : Fin n // j ≠ i} {j : Fin n // j ≠ i} ℂ)
    (hA : ∀ j k, Measurable (fun w => A w j k)) (hB : ∀ j k, Measurable (fun w => B w j k))
    (hAs : ∀ w j k, A w j k = A w k j) (hBs : ∀ w j k, B w j k = B w k j)
    (T : UpperEntries n → ℂ) (hT : Measurable T) :
    let μ := gaussianFrom u t
    let a := t/(n : ℝ)
    let m (w : UpperEntries n) := zeroSites w {i}
    let Q (C : UpperEntries n → Matrix {j : Fin n // j ≠ i} {j : Fin n // j ≠ i} ℂ)
        (w : UpperEntries n) := realRowQuadraticForm (C (m w)) (fun j => symmetricFill w i j) -
      (a : ℂ)*(C (m w)).trace
    let F (w : UpperEntries n) := T (m w)*(Q A w*Q B w)
    Integrable F μ →
      (∫ w, F w ∂μ) = 2*(a : ℂ)^2*(∫ w, T (m w)*(A (m w)*B (m w)).trace ∂μ) := by
  intro μ a m Q F hF
  let J := {j : Fin n // j ≠ i}
  let v := Real.toNNReal a
  let R := Measure.pi fun _ : J => gaussianReal 0 v
  let Z := gaussianReal 0 (Real.toNNReal (2*t/(n : ℝ)))
  let M := μ.map m
  let S (w : UpperEntries n) : ((J → ℝ) × ℝ) × UpperEntries n :=
    (((cavitySplit i w).1,gaussianDiagonalIncrement u w i),m w)
  let K (x : ((J → ℝ) × ℝ) × UpperEntries n) := T x.2 *
    ((realRowQuadraticForm (A x.2) x.1.1-(a : ℂ)*(A x.2).trace)*
      (realRowQuadraticForm (B x.2) x.1.1-(a : ℂ)*(B x.2).trace))
  let U (w : UpperEntries n) := T w*(A w*B w).trace
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  let _ : IsProbabilityMeasure M :=
    Measure.isProbabilityMeasure_map_iff (measurable_zeroSites {i}).aemeasurable |>.2 inferInstance
  have hav : (v : ℝ) = a := Real.coe_toNNReal _ (div_nonneg ht (Nat.cast_nonneg _))
  have hμ : MeasurePreserving S μ ((R.prod Z).prod M) :=
    measurePreserving_gaussianFrom_row_diagonal_minor u hu i ht
  have hMeas (C : UpperEntries n → Matrix J J ℂ) (hC : ∀ j k, Measurable (fun w => C w j k)) :
      Measurable (fun x : ((J → ℝ) × ℝ) × UpperEntries n =>
        realRowQuadraticForm (C x.2) x.1.1-(a : ℂ)*(C x.2).trace) :=
    measurable_centeredGaussianRowForm (Ω := ((J → ℝ) × ℝ) × UpperEntries n)
      (fun x => C x.2) (fun x => x.1.1) a
      (fun j k => (hC j k).comp measurable_snd)
      (fun j => (measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))
  have hK : Measurable K := (hT.comp measurable_snd).mul ((hMeas A hA).mul (hMeas B hB))
  have hU : Measurable U := by
    simp only [U,Matrix.trace,Matrix.diag,Matrix.mul_apply]
    exact hT.mul (Finset.measurable_fun_sum _ fun j _ =>
      Finset.measurable_fun_sum _ fun k _ => (hA j k).mul (hB k j))
  have hKI : Integrable K ((R.prod Z).prod M) := (hμ.integrable_comp hK.aestronglyMeasurable).1 hF
  have hFubini (w : UpperEntries n) : (∫ x, K (x,w) ∂(R.prod Z)) = 2*(a : ℂ)^2*U w := by
    let D (r : J → ℝ) := (realRowQuadraticForm (A w) r-(a : ℂ)*(A w).trace)*
      (realRowQuadraticForm (B w) r-(a : ℂ)*(B w).trace)
    change (∫ x, T w*D x.1 ∂(R.prod Z)) = _
    rw [integral_fun_fst (μ := R) (ν := Z) (fun r => T w*D r), probReal_univ, one_smul,
      integral_const_mul]
    have hWick := (integral_mul_centeredGaussianRow_variance_eq_trace v (A w) (B w) (hAs w) (hBs w)).2
    have hWick' : (∫ r, D r ∂R) = 2*(a : ℂ)^2*(A w*B w).trace := by
      dsimp only at hWick
      have hcast : (v : ℂ) = (a : ℂ) := congrArg Complex.ofReal hav
      simpa only [hcast] using hWick
    rw [hWick']
    unfold U
    ring
  change (∫ w, K (S w) ∂μ) = 2*(a : ℂ)^2*(∫ w, U (m w) ∂μ)
  rw [← integral_map hμ.measurable.aemeasurable hK.aestronglyMeasurable, hμ.map_eq,
    integral_prod_symm K hKI]
  simp_rw [hFubini, integral_const_mul]
  have hM := integral_map (μ := μ) (measurable_zeroSites {i}).aemeasurable hU.aestronglyMeasurable
  rw [hM]

end LevyProbe
