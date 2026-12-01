module

public import Gaussian.DeformedShiftT2NearAxisSolved
public import Gaussian.DeformedShiftWeightedSchurDerivative
import Gaussian.GOEConditioning

/-! The exact near-axis term remains holomorphic in the outer spectral
variable on the stable, two-sign native domain. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

theorem differentiableOn_deformedShiftT2NearAxisSite
    {n : ℕ} (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 ≤ t) {f χ : ℝ → ℝ} (hf : Measurable f)
    (hd : Measurable (deriv (deriv f))) (hD : Integrable (deriv (deriv f)))
    {ell : ℝ} (hEll : 0 ≤ ell) (hFlat : ∀ y, |y| ≤ ell → χ y=1 ∧ deriv χ y=0)
    (i : Fin n) (s : ℝ) :
    DifferentiableOn ℂ (deformedShiftT2NearAxisSite u t f χ i ell s) {z : ℂ | z.im ≠ 0} := by
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let _ : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  let S := {z : ℂ | z.im ≠ 0}
  let b := deformedShiftT2NearAxisTrace i (deriv (deriv f)) ell
  let P := deformedShiftMinorPhase μ f i s
  let V (w : UpperEntries n) := P w*(b w-(∫ v, b v ∂μ))
  let M := 8*ell*(∫ x, |deriv (deriv f) x|)
  let u₀ := deformedShiftMeanSchurDenominator u i t
  let A (z : ℂ) (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
  let H (z : ℂ) := ∫ w, V w*A z w ∂μ
  let m := ∫ w, V w ∂μ
  have hBm : Measurable b := measurable_deformedShiftT2NearAxisTrace i hd ell
  have hVm : Measurable V := (measurable_deformedShiftMinorPhase μ hf i s).mul (hBm.sub_const _)
  have hM : 0 ≤ M := by unfold M; positivity
  have hV₂ : MemLp V 2 μ := (memLp_const M).of_le hVm.aestronglyMeasurable
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg hM]
      change ‖P w*(b w-(∫ v, b v ∂μ))‖ ≤ M
      rw [norm_mul,norm_deformedShiftMinorPhase,one_mul]
      exact norm_centered_deformedShiftT2NearAxisTrace_le i hd hD hEll w)
  have hVI : Integrable V μ := hV₂.integrable (by norm_num)
  have hH : DifferentiableOn ℂ H S := fun z hz =>
    (hasDerivAt_integral_mul_deformedShiftSchurDenominator u i t hVm hV₂ hz).differentiableAt.differentiableWithinAt
  have hU : DifferentiableOn ℂ u₀ S := differentiableOn_deformedShiftMeanSchurDenominator u hu i ht
  refine (hH.sub (hU.mul_const m)).congr ?_
  intro z hz
  let W := deformedShiftT2OuterWeight u t f i s z
  obtain ⟨hW,hW₂⟩ := measurable_memLp_deformedShiftT2OuterWeight u hu ht hf i s hz
  have hWI : Integrable W μ := hW₂.integrable (by norm_num)
  have hEq := integral_deformedShiftT2_nearAxis_covariance_eq_centered_trace i hW hWI hd hD hEll hFlat
  change deformedShiftT2NearAxisSite u t f χ i ell s z =
    ∫ w, W w*(b w-(∫ v, b v ∂μ)) ∂μ at hEq
  rw [hEq]
  have hProduct (w : UpperEntries n) :
      W w*(b w-(∫ v, b v ∂μ)) = V w*A z w-u₀ z*V w := by
    unfold W deformedShiftT2OuterWeight V P A u₀ μ
    ring
  simp_rw [hProduct]
  have hA₂ : MemLp (A z) 2 μ := memLp_deformedShiftSchurDenominator_nat_of_ne u hu i ht hz
    (by norm_num : 0 < (2:ℕ))
  have hProd : Integrable (fun w => V w*A z w) μ :=
    memLp_one_iff_integrable.mp (hV₂.fun_mul hA₂ (r:=1))
  rw [integral_sub hProd (hVI.const_mul (u₀ z)),integral_const_mul]
  rfl

theorem differentiableOn_deformedShiftT2NearAxisSolved
    {n : ℕ} (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 ≤ t) {f χ : ℝ → ℝ} (hf : Measurable f)
    (hd : Measurable (deriv (deriv f))) (hD : Integrable (deriv (deriv f)))
    {ell : ℝ} (hEll : 0 ≤ ell) (hFlat : ∀ y, |y| ≤ ell → χ y=1 ∧ deriv χ y=0) (s : ℝ) :
    DifferentiableOn ℂ (deformedShiftT2NearAxisSolved u t f χ ell s)
      {z : ℂ | z.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t z ≠ 0} := by
  let S := {z : ℂ | z.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t z ≠ 0}
  have hSub : S ⊆ {z : ℂ | z.im ≠ 0} := fun _ hz => hz.1
  have hQ := (differentiableOn_deformedShiftExpectedSchurResponse u hu ht).mono hSub
  unfold deformedShiftT2NearAxisSolved
  apply DifferentiableOn.div _ ((differentiableOn_const (c:=(1:ℂ))).sub hQ) (fun _ hz => hz.2)
  apply DifferentiableOn.fun_sum
  intro i hi
  have hB := (differentiableOn_deformedShiftT2NearAxisSite u hu ht hf hd hD hEll hFlat i s).mono hSub
  have hA := (differentiableOn_deformedShiftMeanSchurDenominator u hu i ht).mono hSub
  exact hB.div (hA.pow 2) fun z hz => pow_ne_zero _ (norm_pos_iff.mp ((abs_pos.mpr hz.1).trans_le
    (abs_im_le_norm_deformedShiftMeanSchurDenominator u i t hz.1)))

end LevyProbe
