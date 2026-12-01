module

public import Gaussian.DeformedShiftWeightedSchurDerivative
public import Gaussian.DeformedShiftHolomorphicStability
import Gaussian.GOEConditioning
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The actual two-height T2 deletion error is holomorphic in its inner
spectral parameter under a square-integrable outer Schur weight. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The weighted expected response is holomorphic, by the exact
resolvent derivative under the same integrable weight. -/
theorem differentiableOn_integral_mul_deformedShiftSchurTraceResponse
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t)
    {W : UpperEntries n → ℂ} (hW : Measurable W) (hW₂ : MemLp W 2 (gaussianFrom u t)) :
    DifferentiableOn ℂ (fun q : ℂ => ∫ w, W w*deformedShiftSchurTraceResponse w i q.re q.im ∂gaussianFrom u t)
      {z : ℂ | z.im ≠ 0} := by
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let _ : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  let H (z : ℂ) := ∫ w, W w*deformedShiftSchurDenominator w i z.re z.im ∂μ
  let S := {z : ℂ | z.im ≠ 0}
  have hH : DifferentiableOn ℂ H S := fun z hz =>
    (hasDerivAt_integral_mul_deformedShiftSchurDenominator u i t hW hW₂ hz).differentiableAt.differentiableWithinAt
  have hS : IsOpen S := (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  refine ((hH.analyticOnNhd hS).deriv.differentiableOn.sub_const (∫ w, W w ∂μ)).congr ?_
  intro z hz
  have hB : MemLp (fun w => deformedShiftSchurTraceResponse w i z.re z.im) 2 μ :=
    memLp_deformedShiftSchurTraceResponse_nat_of_ne u hu i ht hz (by norm_num : 0 < (2:ℕ))
  have hWB : Integrable (fun w => W w*deformedShiftSchurTraceResponse w i z.re z.im) μ :=
    memLp_one_iff_integrable.1 (hW₂.fun_mul hB (r := 1))
  have hWI : Integrable W μ := hW₂.integrable (by norm_num)
  have h := (hasDerivAt_integral_mul_deformedShiftSchurDenominator u i t hW hW₂ hz).deriv
  change deriv H z = _ at h
  change _ = deriv H z-(∫ w, W w ∂μ)
  rw [h]
  simp_rw [mul_add,mul_one]
  rw [integral_add hWI hWB]
  ring

/-- The two linear terms subtracted from the genuine centered deletion
covariance, with exactly the same expected denominators as T1. -/
def deformedShiftT2LinearDeletion {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (i : Fin n) (W : UpperEntries n → ℂ) (z : ℂ) : ℂ :=
  let μ := gaussianFrom u t
  let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
  let B (w : UpperEntries n) := deformedShiftSchurTraceResponse w i z.re z.im
  let a₀ := deformedShiftMeanSchurDenominator u i t z
  let b := ∫ w, B w ∂μ
  show ℂ from -(∫ w, W w*(B w-b) ∂μ)/a₀ + (1+b)/(a₀^2)*(∫ w, W w*(A w-a₀) ∂μ)

/-- The difference between the exact deletion covariance and its signed
linear approximation is holomorphic in the inner spectral argument. -/
theorem differentiableOn_deformedShiftT2DeletionResidual
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t)
    {W : UpperEntries n → ℂ} (hW : Measurable W) (hW₂ : MemLp W 2 (gaussianFrom u t)) :
    DifferentiableOn ℂ (fun z => deformedShiftComplexDeletionCovariance (gaussianFrom u t) i W z-
      deformedShiftT2LinearDeletion u t i W z) {z : ℂ | z.im ≠ 0} := by
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let _ : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  let S := {z : ℂ | z.im ≠ 0}
  let E := deformedShiftMeanSchurDenominator u i t
  let A (z : ℂ) (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
  let B (z : ℂ) (w : UpperEntries n) := deformedShiftSchurTraceResponse w i z.re z.im
  let P (z : ℂ) := ∫ w, B z w ∂μ
  let m := ∫ w, W w ∂μ
  let D (z : ℂ) := ∫ w, W w*(A z w-E z) ∂μ
  let Q (z : ℂ) := ∫ w, W w*(B z w-P z) ∂μ
  have hWI : Integrable W μ := hW₂.integrable (by norm_num)
  have hE : DifferentiableOn ℂ E S := differentiableOn_deformedShiftMeanSchurDenominator u hu i ht
  have hE₀ (z : ℂ) (hz : z ∈ S) : E z ≠ 0 := norm_pos_iff.mp ((abs_pos.mpr hz).trans_le
    (abs_im_le_norm_deformedShiftMeanSchurDenominator u i t hz))
  have hP : DifferentiableOn ℂ P S := by
    have hm := differentiableOn_integral_mul_deformedShiftSchurTraceResponse u hu i ht
      (W := fun _ => 1) measurable_const (memLp_const (μ := μ) (1:ℂ))
    simpa only [one_mul] using hm
  have hLA : DifferentiableOn ℂ (fun z => ∫ w, W w*A z w ∂μ) S := fun z hz =>
    (hasDerivAt_integral_mul_deformedShiftSchurDenominator u i t hW hW₂ hz).differentiableAt.differentiableWithinAt
  have hLB : DifferentiableOn ℂ (fun z => ∫ w, W w*B z w ∂μ) S :=
    differentiableOn_integral_mul_deformedShiftSchurTraceResponse u hu i ht hW hW₂
  have hD : DifferentiableOn ℂ D S := by
    refine (hLA.sub (hE.const_mul m)).congr ?_
    intro z hz
    have hI : MemLp (A z) 2 μ :=
      memLp_deformedShiftSchurDenominator_nat_of_ne u hu i ht hz (by norm_num : 0 < (2:ℕ))
    have hProd : Integrable (fun w => W w*A z w) μ := memLp_one_iff_integrable.1 (hW₂.fun_mul hI (r := 1))
    unfold D
    simp_rw [mul_sub]
    rw [integral_sub hProd (hWI.mul_const _),integral_mul_const,Pi.sub_apply,mul_comm m]
  have hQ : DifferentiableOn ℂ Q S := by
    refine (hLB.sub (hP.const_mul m)).congr ?_
    intro z hz
    have hI : MemLp (B z) 2 μ :=
      memLp_deformedShiftSchurTraceResponse_nat_of_ne u hu i ht hz (by norm_num : 0 < (2:ℕ))
    have hProd : Integrable (fun w => W w*B z w) μ := memLp_one_iff_integrable.1 (hW₂.fun_mul hI (r := 1))
    unfold Q
    simp_rw [mul_sub]
    rw [integral_sub hProd (hWI.mul_const _),integral_mul_const,Pi.sub_apply,mul_comm m]
  have hCov := differentiableOn_deformedShiftComplexDeletionCovariance_of_integrable_weight i hW hWI
  have h₁ : DifferentiableOn ℂ (fun _ : ℂ => (1:ℂ)) S := differentiableOn_const _
  have he := (hQ.neg.div hE hE₀).add
    (((h₁.add hP).div (hE.pow 2) fun z hz => pow_ne_zero _ (hE₀ z hz)).mul hD)
  exact hCov.sub he

end LevyProbe
