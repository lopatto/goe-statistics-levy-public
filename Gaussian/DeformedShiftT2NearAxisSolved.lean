module

public import Gaussian.DeformedShiftT2NearAxisFubini
public import Gaussian.DeformedShiftT2SiteDeletionResidual
public import Gaussian.DeformedShiftHolomorphicLoop
import Gaussian.GOEConditioning

/-! The solved near-axis contribution carries the exact covariance
weight and the same expected denominators as the native T2 term. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

def deformedShiftT2NearAxisSite {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (f χ : ℝ → ℝ) (i : Fin n) (ell s : ℝ) (z : ℂ) : ℂ :=
  ∫ p in deformedShiftT2NearAxis ell, helfferDbarTwice f χ p.1 p.2*
    deformedShiftComplexDeletionCovariance (gaussianFrom u t) i
      (deformedShiftT2OuterWeight u t f i s z) ((p.1:ℂ)+(p.2:ℂ)*Complex.I)

def deformedShiftT2NearAxisSolved {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (f χ : ℝ → ℝ) (ell s : ℝ) (z : ℂ) : ℂ :=
  (∑ i : Fin n, deformedShiftT2NearAxisSite u t f χ i ell s z/
    (deformedShiftMeanSchurDenominator u i t z)^2)/(1-deformedShiftExpectedSchurResponse u t z)

theorem measurable_memLp_deformedShiftT2OuterWeight {n : ℕ} (u : UpperEntries n)
    (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0) {t : ℝ} (ht : 0 ≤ t)
    {f : ℝ → ℝ} (hf : Measurable f) (i : Fin n) (s : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    Measurable (deformedShiftT2OuterWeight u t f i s z) ∧
      MemLp (deformedShiftT2OuterWeight u t f i s z) 2 (gaussianFrom u t) := by
  let μ := gaussianFrom u t
  let P := deformedShiftMinorPhase μ f i s
  let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im-
    deformedShiftMeanSchurDenominator u i t z
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hA : Measurable A :=
    ((continuous_resolventEntry i i z.re z.im hz).measurable.inv.neg).sub_const _
  have hP : Measurable P := measurable_deformedShiftMinorPhase μ hf i s
  have hW : Measurable (deformedShiftT2OuterWeight u t f i s z) := hP.mul hA
  have hA₂ : MemLp A 2 μ := (memLp_deformedShiftSchurDenominator_nat_of_ne u hu i ht hz
    (by norm_num : 0 < (2:ℕ))).sub (memLp_const _)
  refine ⟨hW,hA₂.of_le hW.aestronglyMeasurable (ae_of_all _ fun w => ?_)⟩
  change ‖P w*A w‖ ≤ _
  rw [norm_mul,norm_deformedShiftMinorPhase,one_mul]

theorem norm_centered_deformedShiftT2NearAxisTrace_le
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ] (i : Fin n)
    {d : ℝ → ℝ} (hd : Measurable d) (hD : Integrable d) {ell : ℝ} (hEll : 0 ≤ ell)
    (w : UpperEntries n) :
    let b := deformedShiftT2NearAxisTrace i d ell
    ‖b w-(∫ v, b v ∂μ)‖ ≤ 8*ell*(∫ x, |d x|) := by
  intro b
  let M := 4*ell*(∫ x, |d x|)
  have hBound (w : UpperEntries n) : ‖b w‖ ≤ M := norm_deformedShiftT2NearAxisTrace_le i hd hD hEll w
  have hMean : ‖∫ v, b v ∂μ‖ ≤ M := (norm_integral_le_of_norm_le (integrable_const M)
    (ae_of_all _ hBound)).trans_eq (by rw [integral_const,probReal_univ,one_smul])
  exact (norm_sub_le _ _).trans ((add_le_add (hBound w) hMean).trans_eq (by unfold M; ring))

theorem norm_deformedShiftT2NearAxisSolved_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 ≤ t) {f χ : ℝ → ℝ} (hf : Measurable f)
    (hd : Measurable (deriv (deriv f))) (hD : Integrable (deriv (deriv f)))
    {ell : ℝ} (hEll : 0 ≤ ell) (hFlat : ∀ y, |y| ≤ ell → χ y=1 ∧ deriv χ y=0)
    (s : ℝ) {z : ℂ} (hz : z.im ≠ 0) {L b C M : ℝ} (hL : 0 < L) (hb : 0 < b)
    (hC : 0 ≤ C)
    (hStab : b ≤ ‖1-deformedShiftExpectedSchurResponse u t z‖)
    (hWard : (∑ i : Fin n, ‖(deformedShiftMeanSchurDenominator u i t z)⁻¹‖^2)/(n:ℝ) ≤ C/L)
    (hMoment : ∀ i : Fin n, (∫ w, ‖deformedShiftSchurDenominator w i z.re z.im-
      deformedShiftMeanSchurDenominator u i t z‖ ∂gaussianFrom u t) ≤ M) :
    ‖deformedShiftT2NearAxisSolved u t f χ ell s z‖ ≤
      (8*ell*(∫ x, |deriv (deriv f) x|))*((n:ℝ)*C/L)*M/b := by
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let K := 8*ell*(∫ x, |deriv (deriv f) x|)
  have hK : 0 ≤ K := by unfold K; positivity
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hM : 0 ≤ M := (integral_nonneg fun _ => norm_nonneg _).trans (hMoment ⟨0,hn⟩)
  have hSite (i : Fin n) : ‖deformedShiftT2NearAxisSite u t f χ i ell s z‖ ≤ K*M := by
    let bᵢ := deformedShiftT2NearAxisTrace i (deriv (deriv f)) ell
    let W := deformedShiftT2OuterWeight u t f i s z
    obtain ⟨hW,hW₂⟩ := measurable_memLp_deformedShiftT2OuterWeight u hu ht hf i s hz
    have hWI : Integrable W μ := hW₂.integrable (by norm_num)
    have hExact := integral_deformedShiftT2_nearAxis_covariance_eq_centered_trace i hW hWI hd hD hEll hFlat
    change deformedShiftT2NearAxisSite u t f χ i ell s z =
      ∫ w, W w*(bᵢ w-(∫ v, bᵢ v ∂μ)) ∂μ at hExact
    rw [hExact]
    have hBound (w : UpperEntries n) : ‖bᵢ w-(∫ v, bᵢ v ∂μ)‖ ≤ K :=
      norm_centered_deformedShiftT2NearAxisTrace_le i hd hD hEll w
    have hN : ‖∫ w, W w*(bᵢ w-(∫ v, bᵢ v ∂μ)) ∂μ‖ ≤ ∫ w, K*‖W w‖ ∂μ :=
      norm_integral_le_of_norm_le (hWI.norm.const_mul K)
        (ae_of_all _ fun w => by
          rw [norm_mul,mul_comm K]
          exact mul_le_mul_of_nonneg_left (hBound w) (norm_nonneg (W w)))
    rw [integral_const_mul] at hN
    refine hN.trans (mul_le_mul_of_nonneg_left ?_ hK)
    simp only [W,deformedShiftT2OuterWeight,norm_mul,norm_deformedShiftMinorPhase,one_mul]
    exact hMoment i
  have hSum : (∑ i : Fin n, ‖(deformedShiftMeanSchurDenominator u i t z)⁻¹‖^2) ≤ (n:ℝ)*C/L :=
    ((div_le_iff₀ hN).mp hWard).trans_eq (by ring)
  have hTerm (i : Fin n) :
      ‖deformedShiftT2NearAxisSite u t f χ i ell s z/(deformedShiftMeanSchurDenominator u i t z)^2‖ ≤
        (K*M)*‖(deformedShiftMeanSchurDenominator u i t z)⁻¹‖^2 := by
    rw [norm_div,norm_pow,div_eq_mul_inv,norm_inv,inv_pow]
    exact mul_le_mul_of_nonneg_right (hSite i) (by positivity)
  unfold deformedShiftT2NearAxisSolved
  rw [norm_div]
  refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hTerm i))
    (norm_nonneg _)).trans ?_
  rw [← Finset.mul_sum]
  have hKM : 0 ≤ K*M := mul_nonneg hK hM
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSum hKM) (norm_nonneg _)).trans ?_
  exact (div_le_div_of_nonneg_left (by positivity) hb hStab).trans_eq (by ring)

end LevyProbe
