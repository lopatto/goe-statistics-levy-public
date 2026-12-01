module

public import Gaussian.FactorialTestRealization
public import Gaussian.FreeDensityAffine
public import Gaussian.GOEInterlacing

/-! The exact unfolded factorial observable is invariant under the positive affine chart. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- Positive scaling transports the manuscript's finite eigenvalue enumeration. -/
theorem eigenvalue_smul_of_nonneg {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (x : UpperEntries n) (i : Fin n) :
    eigenvalue (a • x) i = a*eigenvalue x i := by
  rw [← sortedEigenvalue_reindex (a • x) i, ← sortedEigenvalue_reindex x i,
    sortedEigenvalue_smul ha]

/-- `correlation`: rescaling energy, measure and density in one affine chart
leaves the manuscript's unfolded factorial expectation exactly unchanged. -/
theorem factorialTest_map_centered_scale {n k : ℕ} (μ : Measure (UpperEntries n))
    [IsFiniteMeasure μ] {a : ℝ} (ha : 0 < a) (b E ρ : ℝ)
    {F : (Fin k → ℝ) → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ v, ‖F v‖ ≤ B) :
    factorialTest (μ.map (fun x => a • centeredEntries b x)) (a*(E-b)) (ρ/a) F =
      factorialTest μ E ρ F := by
  have hMeas : Measurable (fun x : UpperEntries n => a • centeredEntries b x) := by fun_prop
  rw [factorialTest_map_eq_integral_relabelled μ hMeas.aemeasurable (fun _ => Equiv.refl _)
    (a*(E-b)) (ρ/a) hF hB, factorialTest_eq_integral_factorialSum μ E ρ hF hB]
  apply integral_congr_ae
  refine ae_of_all _ fun x => Finset.sum_congr rfl fun ι _ => congrArg F (funext fun i => ?_)
  change (n : ℝ)*(ρ/a)*(eigenvalue (a • centeredEntries b x) (ι i)-a*(E-b)) =
    (n : ℝ)*ρ*(eigenvalue x (ι i)-E)
  rw [eigenvalue_smul_of_nonneg ha.le, eigenvalue_centeredEntries]
  field_simp [ha.ne']
  ring

/-- `universalityperturbation2`: the exact affine density matching may be
applied directly to the finite Gaussian law at its rescaled variance time. -/
theorem factorialTest_gaussianFrom_centered_scale {n k : ℕ} (x : UpperEntries n)
    {a : ℝ} (ha : 0 < a) (s b E ρ : ℝ)
    {F : (Fin k → ℝ) → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ v, ‖F v‖ ≤ B) :
    factorialTest (gaussianFrom (a • centeredEntries b x) (a^2*s))
      (a*(E-b)) (ρ/a) F = factorialTest (gaussianFrom x s) E ρ F := by
  rw [← gaussianFrom_map_centered_scale x ha.le b s]
  exact factorialTest_map_centered_scale (gaussianFrom x s) ha b E ρ hF hB

/-- The same comparison uses the centered, rescaled diagonal start of the
native coupling theorem, after exact GOE conjugation invariance. -/
theorem factorialTest_gaussianFrom_centeredDiagonal_scale {n k : ℕ} (x : UpperEntries n)
    {a : ℝ} (ha : 0 < a) (s b E ρ : ℝ)
    {F : (Fin k → ℝ) → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ v, ‖F v‖ ≤ B) :
    factorialTest (gaussianFrom (a • centeredDiagonalEntries b x) (a^2*s))
      (a*(E-b)) (ρ/a) F = factorialTest (gaussianFrom x s) E ρ F := by
  have hDiag : a • centeredDiagonalEntries b x =
      diagonalEntries (eigenvalue (a • centeredEntries b x)) := by
    funext ij
    dsimp only [centeredDiagonalEntries, diagonalEntries, Pi.smul_apply, smul_eq_mul]
    rw [eigenvalue_smul_of_nonneg ha.le]
    split_ifs <;> simp
  unfold factorialTest
  rw [hDiag, correlation_gaussianFrom_diagonalEigenvalues]
  exact factorialTest_gaussianFrom_centered_scale x ha s b E ρ hF hB

end LevyProbe
