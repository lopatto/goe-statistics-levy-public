module

public import Gaussian.GOEAtomCoefficient
public import Gaussian.GOEAtomPinned
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp

/-! Identify the leading GOE atom coefficient through its integrals against tests. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory TauCeti
open scoped BigOperators

namespace LevyProbe

/-- The positive oscillator weight before probability normalization. -/
def goeHermiteWeight (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  |(hermiteEvaluationMatrix n x).det|

theorem goeHermiteWeight_nonneg (n : ℕ) (x : Fin n → ℝ) : 0 ≤ goeHermiteWeight n x :=
  abs_nonneg _

theorem continuous_goeHermiteWeight (n : ℕ) : Continuous (goeHermiteWeight n) := by
  have h : Continuous (hermiteEvaluationMatrix n) := by
    unfold hermiteEvaluationMatrix evaluationMatrix
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_hermiteFunction i.val).comp (continuous_apply j)
  exact h.matrix_det.abs

theorem integrable_goeHermiteWeight (n : ℕ) : Integrable (goeHermiteWeight n) :=
  (integrable_det_evaluationMatrix_pi (fun i : Fin n => hermiteFunction i)
    (fun i _ : Fin n => integrable_hermiteFunction i)).abs

private theorem goeHermiteWeight_eq_zero_of_tie {n : ℕ} (x : Fin n → ℝ)
    (hx : ¬Function.Injective x) : goeHermiteWeight n x = 0 := by
  unfold goeHermiteWeight hermiteEvaluationMatrix
  rw [det_evaluationMatrix_eq_zero_of_not_injective _ _ hx, abs_zero]

private theorem goeAtomPartitionCoefficient_eq_sum_marginals {n k : ℕ} (a : Fin k → ℝ) :
    goeAtomPartitionCoefficient n a =
      (∑ ρ : Fin k ↪ Fin n, ∫ x, goeHermiteWeight n x
        ∂(Measure.pi fun i => goeAtomFactor a (goeAtomAssignment ρ i))) /
        goeAbsHermitePartition n volume := by
  unfold goeAtomPartitionCoefficient
  exact congrArg (fun v => v / goeAbsHermitePartition n volume)
    (sum_goeAtomCount_eq_sum_embedding a (goeHermiteWeight n) goeHermiteWeight_eq_zero_of_tie)

theorem measurable_goeAtomPartitionCoefficient (n k : ℕ) :
    Measurable (goeAtomPartitionCoefficient n : (Fin k → ℝ) → ℝ) := by
  change Measurable (fun a : Fin k → ℝ => goeAtomPartitionCoefficient n a)
  simp_rw [goeAtomPartitionCoefficient_eq_sum_marginals]
  exact (Finset.measurable_sum _ (fun ρ _ =>
    measurable_goeAtomAssignmentIntegral ρ (continuous_goeHermiteWeight n).measurable)).div_const _

theorem goeAtomPartitionCoefficient_nonneg {n k : ℕ} (a : Fin k → ℝ) :
    0 ≤ goeAtomPartitionCoefficient n a := by
  rw [goeAtomPartitionCoefficient_eq_sum_marginals]
  exact div_nonneg (Finset.sum_nonneg fun ρ _ => integral_nonneg (goeHermiteWeight_nonneg n))
    (integral_nonneg (goeHermiteWeight_nonneg n))

/-- The finite GOE atom coefficient is integrable over the marked coordinates. -/
theorem integrable_goeAtomPartitionCoefficient (n k : ℕ) :
    Integrable (goeAtomPartitionCoefficient n : (Fin k → ℝ) → ℝ) := by
  change Integrable (fun a : Fin k → ℝ => goeAtomPartitionCoefficient n a)
  simp_rw [goeAtomPartitionCoefficient_eq_sum_marginals]
  exact (integrable_finsetSum _ fun ρ _ =>
    integrable_goeAtomAssignmentIntegral ρ (integrable_goeHermiteWeight n)).div_const _

/-- All ordered distinct marked subtuples of a tuple, with their full multiplicity. -/
def tupleFactorialSum {n k : ℕ} (F : (Fin k → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ ρ : Fin k ↪ Fin n, F (x ∘ ρ)

private theorem integrable_mul_of_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Measurable g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) :
    Integrable (fun x => g x * f x) μ :=
  (hf.norm.const_mul M).mono' (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))

/-- `universalityperturbation2`: pairing the leading GOE atom coefficient
with a bounded test recovers the Hermite weight with every ordered distinct
subtuple marked, divided by the continuous partition. -/
theorem integral_mul_goeAtomPartitionCoefficient {n k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : Measurable F) {M : ℝ} (hM : ∀ a, ‖F a‖ ≤ M) :
    (∫ a, F a * goeAtomPartitionCoefficient n a) =
      (∫ x, tupleFactorialSum F x * goeHermiteWeight n x) / goeAbsHermitePartition n volume := by
  classical
  let I (ρ : Fin k ↪ Fin n) (a : Fin k → ℝ) :=
    ∫ x, goeHermiteWeight n x ∂(Measure.pi fun i => goeAtomFactor a (goeAtomAssignment ρ i))
  have hI (ρ : Fin k ↪ Fin n) : Integrable (I ρ) :=
    integrable_goeAtomAssignmentIntegral ρ (integrable_goeHermiteWeight n)
  have hMarked (ρ : Fin k ↪ Fin n) : Integrable (fun x => F (x ∘ ρ) * goeHermiteWeight n x) :=
    integrable_mul_of_bounded (integrable_goeHermiteWeight n)
      (hF.comp (Measurable.of_eval fun i => measurable_pi_apply (ρ i))) (fun x => hM _)
  simp_rw [goeAtomPartitionCoefficient_eq_sum_marginals, ← mul_div_assoc, Finset.mul_sum,
    tupleFactorialSum, Finset.sum_mul]
  rw [integral_div, integral_finsetSum _ (fun ρ _ => integrable_mul_of_bounded (hI ρ) hF hM),
    integral_finsetSum _ (fun ρ _ => hMarked ρ)]
  congr 1
  apply Finset.sum_congr rfl
  intro ρ _
  exact integral_mul_goeAtomAssignment_eq_embedding ρ F (goeHermiteWeight n) (hMarked ρ)

end LevyProbe
