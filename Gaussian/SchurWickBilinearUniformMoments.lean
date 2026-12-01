module

public import Gaussian.SchurWickBilinearScaled
public import Gaussian.SchurFluctuationAveragingCavityMoments
import Mathlib.MeasureTheory.Function.L2Space

/-! A uniform coefficient bound suffices for Gaussian cavity square integrability. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace LevyProbe

/-- Every centered Gaussian row quadratic with a uniformly bounded measurable
minor coefficient is square integrable in the actual deformed matrix law. -/
theorem memLp_gaussianMinorRowCentered_of_entry_bound
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t)
    (A : UpperEntries n → Matrix {j : Fin n // j ≠ i} {j : Fin n // j ≠ i} ℂ)
    (hA : ∀ j k, Measurable (fun w => A w j k)) {C : ℝ}
    (hBound : ∀ w j k, ‖A w j k‖ ≤ C) :
    let μ := gaussianFrom u t
    let D (w : UpperEntries n) := A (zeroSites w {i})
    let F (w : UpperEntries n) := realRowQuadraticForm (D w) (fun j => symmetricFill w i j) -
      ((t/(n : ℝ) : ℝ) : ℂ)*(D w).trace
    MemLp F 2 μ := by
  intro μ D F
  let J := {j : Fin n // j ≠ i}
  let S (w : UpperEntries n) := ∑ j : J, ∑ k : J, ‖D w j k‖^2
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have hD (j k : J) : Measurable (fun w => D w j k) := (hA j k).comp (measurable_zeroSites {i})
  have hF : Measurable F := measurable_centeredGaussianRowForm D (fun w j => symmetricFill w i j)
    (t/(n : ℝ)) hD (fun j => measurable_pi_apply (rowUpperIndex i j.val))
  have hS : Measurable S := Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun k _ =>
    (hD j k).norm.pow_const 2
  have hS₀ (w : UpperEntries n) : 0 ≤ S w := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hSC (w : UpperEntries n) : S w ≤ ((Fintype.card J : ℝ)^2*C^2) := by
    calc
      _ ≤ ∑ _ : J, ∑ _ : J, C^2 := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hBound (zeroSites w {i}) j k) 2
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
  have hSI : Integrable S μ := (integrable_const _).mono' hS.aestronglyMeasurable (ae_of_all _ fun w => by
    rw [Real.norm_of_nonneg (hS₀ w)]
    exact hSC w)
  have hSqrt : Integrable (fun w => (Real.sqrt (S w))^2) μ :=
    hSI.congr (ae_of_all _ fun w => (Real.sq_sqrt (hS₀ w)).symm)
  exact (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).2
    (integrable_norm_pow_gaussianMinorRowCentered_and_integral_le u hu i ht A hA
      (k := 2) (by omega) hSqrt).1

end LevyProbe
