module

public import Gaussian.SchurWickCubicScaled
public import Gaussian.DeformedShiftCavityProduct

/-! The exact signed cubic Wick contraction under a genuine Gaussian-law cavity tilt. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal

namespace LevyProbe

/-- Conditioning on the complementary matrix preserves the signed cubic
row identity under every measurable minor tilt for which the tested cube
is integrable. -/
theorem integral_mul_cube_gaussianMinorRowCentered_eq_trace
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t)
    (A : UpperEntries n → Matrix {j : Fin n // j ≠ i} {j : Fin n // j ≠ i} ℂ)
    (hA : ∀ j k, Measurable (fun w => A w j k)) (hSym : ∀ w j k, A w j k = A w k j)
    (T : UpperEntries n → ℂ) (hT : Measurable T) :
    let μ := gaussianFrom u t
    let a := t/(n : ℝ)
    let m (w : UpperEntries n) := zeroSites w {i}
    let Q (w : UpperEntries n) := realRowQuadraticForm (A (m w)) (fun j => symmetricFill w i j)-
      (a : ℂ)*(A (m w)).trace
    Integrable (fun w => T (m w)*(Q w)^3) μ →
      (∫ w, T (m w)*(Q w)^3 ∂μ) = 8*(a : ℂ)^3*(∫ w, T (m w)*((A (m w))^3).trace ∂μ) := by
  intro μ a m Q hF
  let J := {j : Fin n // j ≠ i}
  let v := Real.toNNReal a
  let R := Measure.pi fun _ : J => gaussianReal 0 v
  let Z := gaussianReal 0 (Real.toNNReal (2*t/(n : ℝ)))
  let M := μ.map m
  let S (w : UpperEntries n) : ((J → ℝ) × ℝ) × UpperEntries n :=
    (((cavitySplit i w).1,gaussianDiagonalIncrement u w i),m w)
  let K (x : ((J → ℝ) × ℝ) × UpperEntries n) := T x.2*
    (realRowQuadraticForm (A x.2) x.1.1-(a : ℂ)*(A x.2).trace)^3
  let U (w : UpperEntries n) := T w*((A w)^3).trace
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  let _ : IsProbabilityMeasure M :=
    Measure.isProbabilityMeasure_map_iff (measurable_zeroSites {i}).aemeasurable |>.2 inferInstance
  have hav : (v : ℝ)=a := Real.coe_toNNReal _ (div_nonneg ht (Nat.cast_nonneg _))
  have hμ : MeasurePreserving S μ ((R.prod Z).prod M) :=
    measurePreserving_gaussianFrom_row_diagonal_minor u hu i ht
  have hMeas : Measurable (fun x : ((J → ℝ) × ℝ) × UpperEntries n =>
      realRowQuadraticForm (A x.2) x.1.1-(a : ℂ)*(A x.2).trace) :=
    measurable_centeredGaussianRowForm (Ω := ((J → ℝ) × ℝ) × UpperEntries n)
      (fun x => A x.2) (fun x => x.1.1) a
      (fun j k => (hA j k).comp measurable_snd)
      (fun j => (measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))
  have hK : Measurable K := (hT.comp measurable_snd).mul (hMeas.pow_const 3)
  have hU : Measurable U := by
    simp only [U,pow_succ,pow_zero,one_mul,Matrix.trace,Matrix.diag,Matrix.mul_apply]
    exact hT.mul (Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun k _ =>
      (Finset.measurable_fun_sum _ fun l _ => (hA j l).mul (hA l k)).mul (hA k j))
  have hKI : Integrable K ((R.prod Z).prod M) := (hμ.integrable_comp hK.aestronglyMeasurable).1 hF
  have hFubini (w : UpperEntries n) : (∫ x, K (x,w) ∂(R.prod Z)) = 8*(a : ℂ)^3*U w := by
    let D (r : J → ℝ) := (realRowQuadraticForm (A w) r-(a : ℂ)*(A w).trace)^3
    change (∫ x, T w*D x.1 ∂(R.prod Z)) = _
    rw [integral_fun_fst (μ := R) (ν := Z) (fun r => T w*D r),probReal_univ,one_smul,integral_const_mul]
    have hWick := (integral_cube_centeredGaussianRow_variance_eq_trace v (A w) (hSym w)).2
    have hCast : (v : ℂ)=(a : ℂ) := congrArg Complex.ofReal hav
    have he : (∫ r, D r ∂R) = 8*(a : ℂ)^3*((A w)^3).trace := by
      simpa only [hCast] using hWick
    rw [he]
    unfold U
    ring
  change (∫ w, K (S w) ∂μ) = 8*(a : ℂ)^3*(∫ w, U (m w) ∂μ)
  rw [← integral_map hμ.measurable.aemeasurable hK.aestronglyMeasurable,hμ.map_eq,
    integral_prod_symm K hKI]
  simp_rw [hFubini,integral_const_mul]
  rw [integral_map (μ := μ) (measurable_zeroSites {i}).aemeasurable hU.aestronglyMeasurable]

end LevyProbe
