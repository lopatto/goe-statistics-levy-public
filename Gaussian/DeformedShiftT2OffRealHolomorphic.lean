module

public import Gaussian.DeformedShiftT2OffRealTrace
public import Gaussian.DeformedShiftT2NearAxisHolomorphic
import Gaussian.GOEConditioning

/-! A fixed bounded observation of the inner deletion trace preserves
holomorphy in the outer Schur coordinate. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

theorem differentiableOn_deformedShiftT2_weightedCenteredObservation
    {n : ℕ} (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : Measurable f) (i : Fin n) (s : ℝ)
    {b : UpperEntries n → ℂ} (hb : Measurable b) {M : ℝ} (hM : 0 ≤ M) (hBb : ∀ w, ‖b w‖ ≤ M) :
    let μ := gaussianFrom u t
    DifferentiableOn ℂ (fun z => ∫ w, deformedShiftT2OuterWeight u t f i s z w*
      (b w-(∫ v, b v ∂μ)) ∂μ) {z : ℂ | z.im ≠ 0} := by
  intro μ
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let _ : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  let S := {z : ℂ | z.im ≠ 0}
  let P := deformedShiftMinorPhase μ f i s
  let V (w : UpperEntries n) := P w*(b w-(∫ v, b v ∂μ))
  let u₀ := deformedShiftMeanSchurDenominator u i t
  let A (z : ℂ) (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
  let H (z : ℂ) := ∫ w, V w*A z w ∂μ
  let m := ∫ w, V w ∂μ
  have hm : ‖∫ v, b v ∂μ‖ ≤ M := (norm_integral_le_of_norm_le (integrable_const M)
    (ae_of_all _ hBb)).trans_eq (by rw [integral_const,probReal_univ,one_smul])
  have hVm : Measurable V := (measurable_deformedShiftMinorPhase μ hf i s).mul (hb.sub_const _)
  have hV₂ : MemLp V 2 μ := (memLp_const (2*M)).of_le hVm.aestronglyMeasurable
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (by positivity)]
      change ‖P w*(b w-(∫ v, b v ∂μ))‖ ≤ _
      rw [norm_mul,norm_deformedShiftMinorPhase,one_mul]
      exact (norm_sub_le _ _).trans ((add_le_add (hBb w) hm).trans_eq (by ring)))
  have hVI : Integrable V μ := hV₂.integrable (by norm_num)
  have hH : DifferentiableOn ℂ H S := fun z hz =>
    (hasDerivAt_integral_mul_deformedShiftSchurDenominator u i t hVm hV₂ hz).differentiableAt.differentiableWithinAt
  have hU : DifferentiableOn ℂ u₀ S := differentiableOn_deformedShiftMeanSchurDenominator u hu i ht
  refine (hH.sub (hU.mul_const m)).congr ?_
  intro z hz
  let W := deformedShiftT2OuterWeight u t f i s z
  have hProduct (w : UpperEntries n) :
      W w*(b w-(∫ v, b v ∂μ)) = V w*A z w-u₀ z*V w := by
    unfold W deformedShiftT2OuterWeight V P A u₀ μ
    ring
  change (∫ w, W w*(b w-(∫ v, b v ∂μ)) ∂μ) = H z-u₀ z*m
  simp_rw [hProduct]
  have hA₂ : MemLp (A z) 2 μ := memLp_deformedShiftSchurDenominator_nat_of_ne u hu i ht hz
    (by norm_num : 0 < (2:ℕ))
  have hProd : Integrable (fun w => V w*A z w) μ :=
    memLp_one_iff_integrable.mp (hV₂.fun_mul hA₂ (r:=1))
  rw [integral_sub hProd (hVI.const_mul (u₀ z)),integral_const_mul]

def deformedShiftT2OffRealSite {n : ℕ} (u : UpperEntries n) (t : ℝ) (f : ℝ → ℝ)
    (i : Fin n) (s : ℝ) (A : ℝ × ℝ → ℂ) (S : Set (ℝ × ℝ)) (z : ℂ) : ℂ :=
  ∫ p in S, A p*deformedShiftComplexDeletionCovariance (gaussianFrom u t) i
    (deformedShiftT2OuterWeight u t f i s z) ((p.1:ℂ)+(p.2:ℂ)*Complex.I)

def deformedShiftT2OffRealSolved {n : ℕ} (u : UpperEntries n) (t : ℝ) (f : ℝ → ℝ)
    (s : ℝ) (A : ℝ × ℝ → ℂ) (S : Set (ℝ × ℝ)) (z : ℂ) : ℂ :=
  (∑ i, deformedShiftT2OffRealSite u t f i s A S z/
    (deformedShiftMeanSchurDenominator u i t z)^2)/(1-deformedShiftExpectedSchurResponse u t z)

theorem differentiableOn_deformedShiftT2OffRealSite
    {n : ℕ} (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : Measurable f) (i : Fin n) (s : ℝ)
    {A : ℝ × ℝ → ℂ} (hA : Measurable A) {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    (hN : ∀ p ∈ D, p.2 ≠ 0) (hE : IntegrableOn (fun p => 2*‖A p‖/|p.2|) D) :
    DifferentiableOn ℂ (deformedShiftT2OffRealSite u t f i s A D) {z : ℂ | z.im ≠ 0} := by
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let b := deformedShiftT2OffRealTrace i A D
  let M := ∫ p in D, 2*‖A p‖/|p.2|
  have hM : 0 ≤ M := integral_nonneg fun _ => by positivity
  have hBb : ∀ w, ‖b w‖ ≤ M := norm_deformedShiftT2OffRealTrace_le i hD hN hE
  have h := differentiableOn_deformedShiftT2_weightedCenteredObservation u hu ht hf i s
    (measurable_deformedShiftT2OffRealTrace i hA D) hM hBb
  refine h.congr ?_
  intro z hz
  obtain ⟨hW,hW₂⟩ := measurable_memLp_deformedShiftT2OuterWeight u hu ht hf i s hz
  exact integral_deformedShiftT2_offReal_covariance_eq_centered_trace i hW
    (hW₂.integrable (by norm_num)) hA hD hN hE

theorem differentiableOn_deformedShiftT2OffRealSolved
    {n : ℕ} (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ)
    {A : ℝ × ℝ → ℂ} (hA : Measurable A) {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    (hN : ∀ p ∈ D, p.2 ≠ 0) (hE : IntegrableOn (fun p => 2*‖A p‖/|p.2|) D) :
    DifferentiableOn ℂ (deformedShiftT2OffRealSolved u t f s A D)
      {z : ℂ | z.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t z ≠ 0} := by
  let S := {z : ℂ | z.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t z ≠ 0}
  have hSub : S ⊆ {z : ℂ | z.im ≠ 0} := fun _ hz => hz.1
  have hQ := (differentiableOn_deformedShiftExpectedSchurResponse u hu ht).mono hSub
  unfold deformedShiftT2OffRealSolved
  apply DifferentiableOn.div _ ((differentiableOn_const (c:=(1:ℂ))).sub hQ) (fun _ hz => hz.2)
  apply DifferentiableOn.fun_sum
  intro i hi
  have hB := (differentiableOn_deformedShiftT2OffRealSite u hu ht hf i s hA hD hN hE).mono hSub
  have hU := (differentiableOn_deformedShiftMeanSchurDenominator u hu i ht).mono hSub
  exact hB.div (hU.pow 2) fun z hz => pow_ne_zero _ (norm_pos_iff.mp ((abs_pos.mpr hz.1).trans_le
    (abs_im_le_norm_deformedShiftMeanSchurDenominator u i t hz.1)))

end LevyProbe
