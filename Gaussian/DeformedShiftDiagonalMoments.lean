module

public import Gaussian.DeformedShiftCavityProduct
import Gaussian.GOEDysonCoefficients
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! Diagonal increments integrate independently of a row-and-minor test. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyProbe

/-- Factor out a diagonal moment from an integrable test of the off-diagonal
row and the complementary minor in the actual deformed matrix law. -/
theorem integral_mul_pow_gaussianDiagonalIncrement_row_minor
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t)
    (T : (({j : Fin n // j ≠ i} → ℝ) × UpperEntries n) → ℂ) (hT : Measurable T) (k : ℕ) :
    let μ := gaussianFrom u t
    let F (w : UpperEntries n) := T ((cavitySplit i w).1,zeroSites w {i})
    let D (w : UpperEntries n) := (gaussianDiagonalIncrement u w i : ℂ)
    let Z := gaussianReal 0 (Real.toNNReal (2*t/(n : ℝ)))
    Integrable F μ → Integrable (fun w => F w*D w^k) μ →
      (∫ w, F w*D w^k ∂μ) = (∫ w, F w ∂μ)*(∫ x : ℝ, (x : ℂ)^k ∂Z) := by
  intro μ F D Z hF hFD
  let J := {j : Fin n // j ≠ i}
  let R := Measure.pi fun _ : J => gaussianReal 0 (Real.toNNReal (t/(n : ℝ)))
  let M := μ.map (fun w => zeroSites w {i})
  let P := (R.prod Z).prod M
  let S (w : UpperEntries n) : ((J → ℝ) × ℝ) × UpperEntries n :=
    (((cavitySplit i w).1,gaussianDiagonalIncrement u w i),zeroSites w {i})
  let G (x : ((J → ℝ) × ℝ) × UpperEntries n) := T (x.1.1,x.2)
  let H (x : ((J → ℝ) × ℝ) × UpperEntries n) := G x*(x.1.2 : ℂ)^k
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  let _ : IsProbabilityMeasure M :=
    Measure.isProbabilityMeasure_map_iff (measurable_zeroSites {i}).aemeasurable |>.2 inferInstance
  have hP : MeasurePreserving S μ P := measurePreserving_gaussianFrom_row_diagonal_minor u hu i ht
  have hG : Measurable G := hT.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hH : Measurable H := hG.mul ((Complex.continuous_ofReal.measurable.comp
    (measurable_snd.comp measurable_fst)).pow_const k)
  have hGI : Integrable G P := (hP.integrable_comp hG.aestronglyMeasurable).1 hF
  have hHI : Integrable H P := (hP.integrable_comp hH.aestronglyMeasurable).1 hFD
  have hGM : (∫ w, F w ∂μ) = ∫ x, G x ∂P := by
    change (∫ w, G (S w) ∂μ) = _
    rw [← hP.map_eq, integral_map hP.measurable.aemeasurable hG.aestronglyMeasurable]
  change (∫ w, H (S w) ∂μ) = _
  rw [← integral_map hP.measurable.aemeasurable hH.aestronglyMeasurable, hP.map_eq, hGM,
    integral_prod_symm H hHI, integral_prod_symm G hGI]
  have hA (m : UpperEntries n) : (∫ x, H (x,m) ∂(R.prod Z)) =
      (∫ r, T (r,m) ∂R)*(∫ x : ℝ, (x : ℂ)^k ∂Z) :=
    integral_prod_mul (μ := R) (ν := Z) (fun r => T (r,m)) (fun x : ℝ => (x : ℂ)^k)
  have hB (m : UpperEntries n) : (∫ x, G (x,m) ∂(R.prod Z)) = ∫ r, T (r,m) ∂R := by
    change (∫ x, T (x.1,m) ∂(R.prod Z)) = _
    rw [integral_fun_fst (μ := R) (ν := Z) (fun r => T (r,m)), probReal_univ, one_smul]
  simp_rw [hA,hB,integral_mul_const]

/-- The actual Gaussian diagonal factor in these cavity identities has zero first moment. -/
theorem integral_gaussianDiagonalVariance_coordinate (t : ℝ) (n : ℕ) :
    (∫ x : ℝ, (x : ℂ) ∂gaussianReal 0 (Real.toNNReal (2*t/(n : ℝ)))) = 0 := by
  rw [integral_complex_ofReal]
  have h : (∫ x : ℝ, x ∂gaussianReal 0 (Real.toNNReal (2*t/(n : ℝ)))) = 0 := integral_id_gaussianReal
  rw [h, Complex.ofReal_zero]

/-- Its second moment is the real GOE diagonal variance (2t/n). -/
theorem integral_sq_gaussianDiagonalVariance_coordinate {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (∫ x : ℝ, (x : ℂ)^2 ∂gaussianReal 0 (Real.toNNReal (2*t/(n : ℝ)))) =
      Complex.ofReal (2*t/(n : ℝ)) := by
  simp_rw [← Complex.ofReal_pow,integral_complex_ofReal,integral_sq_gaussianReal_zero_mean,
    Real.coe_toNNReal _ (by positivity : 0 ≤ 2*t/(n : ℝ))]

end LevyProbe
