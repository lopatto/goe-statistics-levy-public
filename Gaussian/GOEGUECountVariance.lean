module

public import Gaussian.GOEGUECount
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-! The restriction-Gram trace and its exact cross-boundary variance integral. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set TauCeti
open scoped BigOperators

namespace LevyProbe

/-- Orthogonality makes the two complementary restriction Gram matrices sum to the identity. -/
theorem hermiteRestrictionGram_add_compl (n : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    hermiteRestrictionGram n s + hermiteRestrictionGram n sᶜ = 1 := by
  classical
  ext i j
  simp only [Matrix.add_apply, hermiteRestrictionGram, Matrix.of_apply]
  rw [integral_add_compl hs (integrable_hermiteFunction_mul i j),
    integral_hermiteFunction_mul_hermiteFunction, Matrix.one_apply]
  simp only [Fin.val_inj]

/-- The variance trace is exactly the squared projection kernel integrated
between a measurable set and its complement. -/
theorem trace_hermiteRestrictionGram_variance_eq_cross (n : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    (hermiteRestrictionGram n s * (1 - hermiteRestrictionGram n s)).trace =
      ∫ z : ℝ × ℝ, (∑ i ∈ Finset.range n, hermiteFunction i z.1 * hermiteFunction i z.2) ^ 2
        ∂((volume.restrict s).prod (volume.restrict sᶜ)) := by
  let A := hermiteRestrictionGram n s
  let B := hermiteRestrictionGram n sᶜ
  let μ := (volume : Measure ℝ).restrict s
  let ν := (volume : Measure ℝ).restrict sᶜ
  let f (i j : Fin n) (x : ℝ) := hermiteFunction i x * hermiteFunction j x
  let F (i j : Fin n) (z : ℝ × ℝ) := f i j z.1 * f i j z.2
  have hComp : 1 - A = B := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (hermiteRestrictionGram_add_compl n hs).symm
  have hInt (i j : Fin n) : Integrable (F i j) (μ.prod ν) :=
    (integrable_hermiteFunction_mul i j).integrableOn.mul_prod
      (integrable_hermiteFunction_mul i j).integrableOn
  have hSq (z : ℝ × ℝ) : (∑ i ∈ Finset.range n, hermiteFunction i z.1 * hermiteFunction i z.2) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, F i j z := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => hermiteFunction i z.1 * hermiteFunction i z.2),
      pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by dsimp [F, f]; ring
  simp_rw [hSq]
  change (A * (1 - A)).trace = ∫ z, ∑ i : Fin n, ∑ j : Fin n, F i j z ∂(μ.prod ν)
  rw [hComp, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hInt i j))]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hInt i j)]
  apply Finset.sum_congr rfl
  intro j _
  change (∫ x, f i j x ∂μ) * (∫ y, f j i y ∂ν) = ∫ z, f i j z.1 * f i j z.2 ∂(μ.prod ν)
  rw [integral_prod_mul]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)

/-- Each squared Hermite function places half of its mass on the negative half-line. -/
theorem integral_hermiteFunction_sq_Iio_zero (n : ℕ) :
    (∫ x in Iio (0 : ℝ), hermiteFunction n x * hermiteFunction n x) = 1 / 2 := by
  let f (x : ℝ) := hermiteFunction n x * hermiteFunction n x
  have hf : Integrable f := integrable_hermiteFunction_mul n n
  have hEven (x : ℝ) : f (-x) = f x := by
    unfold f
    simp only [hermiteFunction_neg, ← pow_two, mul_pow, ← pow_mul]
    rw [Nat.mul_comm n 2, pow_mul]
    norm_num
  have hFull : ∫ x, f x = 1 := by
    unfold f
    rw [integral_hermiteFunction_mul_hermiteFunction]
    simp
  have hSpl := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hf
  rw [compl_Iic, hFull] at hSpl
  have hFlip := integral_comp_neg_Iic 0 f
  simp_rw [hEven, neg_zero] at hFlip
  change (∫ x in Iio (0 : ℝ), f x) = 1 / 2
  rw [← integral_Iic_eq_integral_Iio]
  linarith only [hSpl, hFlip]

/-- The unitary half-line count is centered at half the total number of coordinates. -/
theorem trace_hermiteRestrictionGram_Iio_zero (n : ℕ) :
    (hermiteRestrictionGram n (Iio 0)).trace = (n : ℝ) / 2 := by
  simp only [Matrix.trace, Matrix.diag, hermiteRestrictionGram, Matrix.of_apply,
    integral_hermiteFunction_sq_Iio_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    div_eq_mul_inv, one_mul]

end LevyProbe
