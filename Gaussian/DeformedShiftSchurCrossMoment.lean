module

public import Gaussian.DeformedShiftSchurNonrealMoments
public import Gaussian.SchurWickBilinearConditioning
import Mathlib.MeasureTheory.Function.L2Space

/-! Two-height off-diagonal covariance of the exact LSY denominator and deletion response. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix ENNReal

namespace LevyProbe

/-- The centered squared-resolvent response is square integrable in the
actual Gaussian ensemble by its exact conditional Ward variance. -/
theorem memLp_deformedShiftSchurTraceResponseCentered
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    MemLp (fun w => deformedShiftSchurTraceResponseCentered w i t E η) 2 (gaussianFrom u t) := by
  let J := {j : Fin n // j ≠ i}
  let B (w : UpperEntries n) := minorResolvent w i E η * minorResolvent w i E η
  have hB (j k : J) : Measurable (fun w => B w j k) := by
    simp only [B, Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun l _ =>
      (measurable_minorResolvent_apply i j l E hη.ne').mul (measurable_minorResolvent_apply i l k E hη.ne')
  have hQ : Measurable (fun w => deformedShiftSchurTraceResponseCentered w i t E η) := by
    simp_rw [deformedShiftSchurTraceResponseCentered, deformedShiftSchurTraceResponse_eq_realRowQuadraticForm _ i E hη]
    exact measurable_centeredGaussianRowForm B (fun w j => symmetricFill w j i) (t/(n : ℝ)) hB
      (fun j => measurable_pi_apply (rowUpperIndex j.val i))
  exact (memLp_two_iff_integrable_sq_norm hQ.aestronglyMeasurable).2
    (integral_norm_sq_deformedShiftSchurTraceResponseCentered_eq_frobenius u hu i ht E hη).1

/-- The first contraction in LSY v4 (6.95) is the trace of the first
resolvent against the square of the other. This formula holds against any
bounded measurable test of the complementary cavity. -/
theorem integral_mul_gaussianSchurFluctuation_deformedShiftSchurTraceResponseCentered_eq_trace_of_ne
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (E E' : ℝ) {η η' : ℝ} (hη : η ≠ 0) (hη' : η' ≠ 0)
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : ∀ w, ‖T w‖ ≤ C) :
    let μ := gaussianFrom u t
    let a := t/(n : ℝ)
    let W (w : UpperEntries n) := T (zeroSites w {i})
    let A (w : UpperEntries n) := minorResolvent w i E η
    let B (w : UpperEntries n) := minorResolvent w i E' η' * minorResolvent w i E' η'
    let Q₁ (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ E η
    let Q₂ (w : UpperEntries n) := deformedShiftSchurTraceResponseCentered w i t E' η'
    (∫ w, W w*(Q₁ w*Q₂ w) ∂μ) = 2*(a : ℂ)^2*(∫ w, W w*(A w*B w).trace ∂μ) := by
  intro μ a W A B Q₁ Q₂
  let J := {j : Fin n // j ≠ i}
  let p (w : UpperEntries n) := zeroSites w {i}
  let _ : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hW : Measurable W := hT.comp (measurable_zeroSites {i})
  have hInt : Integrable (fun w => W w*(Q₁ w*Q₂ w)) μ := by
    have h₁ : MemLp Q₁ 2 μ := memLp_gaussianSchurFluctuation_empty_of_ne u hu i ht E hη
    have h₂ : MemLp Q₂ 2 μ := memLp_deformedShiftSchurTraceResponseCentered_of_ne u hu i ht E' hη'
    exact (memLp_one_iff_integrable.1 (h₁.fun_mul h₂ (r := 1))).bdd_mul
      hW.aestronglyMeasurable (ae_of_all _ fun w => hC (p w))
  have hA (j k : J) : Measurable (fun w => A w j k) := measurable_minorResolvent_apply i j k E hη
  have hB (j k : J) : Measurable (fun w => B w j k) := by
    simp only [B, Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun l _ =>
      (measurable_minorResolvent_apply i j l E' hη').mul (measurable_minorResolvent_apply i l k E' hη')
  have hAs (w : UpperEntries n) (j k : J) : A w j k = A w k j := by
    exact congrArg (fun M : Matrix J J ℂ => M k j) (transpose_minorResolvent_eq_self_of_ne w i E hη)
  have hBs (w : UpperEntries n) (j k : J) : B w j k = B w k j := by
    have hT : (B w)ᵀ = B w := by
      simp only [B, Matrix.transpose_mul, transpose_minorResolvent_eq_self_of_ne w i E' hη']
    exact congrArg (fun M : Matrix J J ℂ => M k j) hT
  have hAeq (w : UpperEntries n) : A (p w) = A w := minorResolvent_zeroSites_singleton w i E η
  have hBeq (w : UpperEntries n) : B (p w) = B w := by
    simp only [B,p,minorResolvent_zeroSites_singleton]
  have h₁ (w : UpperEntries n) : realRowQuadraticForm (A (p w)) (fun j => symmetricFill w i j)-
      (a : ℂ)*(A (p w)).trace = Q₁ w := by
    rw [hAeq]
    simp only [A,Q₁,gaussianSchurFluctuation,excludedSchurCoefficient_empty _ _ _ _ hη,a]
  have h₂ (w : UpperEntries n) : realRowQuadraticForm (B (p w)) (fun j => symmetricFill w i j)-
      (a : ℂ)*(B (p w)).trace = Q₂ w := by
    have hRow : (fun j : J => symmetricFill w i j) = fun j : J => symmetricFill w j i := by
      funext j
      simp only [symmetricFill, min_comm, max_comm]
    rw [hBeq,hRow]
    simp only [B,Q₂,deformedShiftSchurTraceResponseCentered,deformedShiftSchurTraceResponse_eq_realRowQuadraticForm_of_ne _ i E' hη',a]
    rfl
  have h := integral_mul_gaussianMinorRowCentered_product_eq_trace u hu i ht A B hA hB hAs hBs T hT
  dsimp only at h
  simp only [p,a] at h₁ h₂ hAeq hBeq
  simp only [h₁,h₂] at h
  simp only [hAeq,hBeq] at h
  exact h hInt

theorem integral_mul_gaussianSchurFluctuation_deformedShiftSchurTraceResponseCentered_eq_trace
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (E E' : ℝ) {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η')
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : ∀ w, ‖T w‖ ≤ C) :
    let μ := gaussianFrom u t
    let a := t/(n : ℝ)
    let W (w : UpperEntries n) := T (zeroSites w {i})
    let A (w : UpperEntries n) := minorResolvent w i E η
    let B (w : UpperEntries n) := minorResolvent w i E' η' * minorResolvent w i E' η'
    let Q₁ (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ E η
    let Q₂ (w : UpperEntries n) := deformedShiftSchurTraceResponseCentered w i t E' η'
    (∫ w, W w*(Q₁ w*Q₂ w) ∂μ) = 2*(a : ℂ)^2*(∫ w, W w*(A w*B w).trace ∂μ) :=
  integral_mul_gaussianSchurFluctuation_deformedShiftSchurTraceResponseCentered_eq_trace_of_ne
    u hu i ht E E' hη.ne' hη'.ne' T hT hC

end LevyProbe
