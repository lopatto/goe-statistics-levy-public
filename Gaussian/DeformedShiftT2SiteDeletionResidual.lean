module

public import Gaussian.DeformedShiftT2SubstitutionMoments
public import Gaussian.DeformedShiftT2HolomorphicLinear
public import Gaussian.DeformedShiftMinorPhase
import Gaussian.GOEConditioning

/-! The two inner deletion errors are evaluated at the exact outer
minor phase times the centered Schur denominator used by T2. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The genuine outer T2 weight contains the unbounded centered Schur
variable, with its exact square-integrable scale. -/
def deformedShiftT2OuterWeight {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (f : ℝ → ℝ) (i : Fin n) (s : ℝ) (z : ℂ) (w : UpperEntries n) : ℂ :=
  deformedShiftMinorPhase (gaussianFrom u t) f i s w*
    (deformedShiftSchurDenominator w i z.re z.im-deformedShiftMeanSchurDenominator u i t z)

/-- The actual inner-phase covariance has the source's two residuals
under the actual measurable L² outer Schur tilt. -/
theorem norm_deformedShift_T2_siteDeletionResidual_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z q : ℂ} (hz : z.im ≠ 0) (hq : q.im ≠ 0)
    {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ)
    {S : Set (UpperEntries n)} (hS : MeasurableSet S) {L : ℝ} (hL : 0 < L)
    (hFloor : ∀ w ∈ S, L ≤ ‖deformedShiftSchurDenominator w i q.re q.im‖)
    {α₀ α β B₀ : ℝ} (hα₀ : 0 ≤ α₀) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let μ := gaussianFrom u t
    let X (v : ℂ) (w : UpperEntries n) := deformedShiftSchurDenominator w i v.re v.im-
      deformedShiftMeanSchurDenominator u i t v
    let B (w : UpperEntries n) := deformedShiftSchurTraceResponse w i q.re q.im
    let b := ∫ w, B w ∂μ
    let Y (w : UpperEntries n) := B w-b
    let W := deformedShiftT2OuterWeight u t f i s z
    μ.real Sᶜ ≤ (|q.im|/L)^4 →
    (∫ w, ‖X z w‖^2 ∂μ) ≤ α₀^2 →
    (∫ w, ‖X q w‖^4 ∂μ) ≤ α^4 → (∫ w, ‖X q w‖^8 ∂μ) ≤ α^8 →
    (∫ w, ‖X q w‖^16 ∂μ) ≤ α^16 →
    (∫ w, ‖Y w‖^4 ∂μ) ≤ β^4 → (∫ w, ‖Y w‖^8 ∂μ) ≤ β^8 → ‖1+b‖ ≤ B₀ →
    ‖deformedShiftComplexDeletionCovariance μ i W q-deformedShiftT2LinearDeletion u t i W q‖ ≤
      α₀/‖deformedShiftMeanSchurDenominator u i t q‖^2*(α*β+4*α^2*(B₀+β)/L) := by
  intro μ X B b Y W hp hX₂ hX₄ hX₈ hX₁₆ hY₄ hY₈ hB₀
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hXm : Measurable (X z) :=
    ((continuous_resolventEntry i i z.re z.im hz).measurable.inv.neg).sub_const _
  have hD : MemLp (X z) 2 μ := (memLp_deformedShiftSchurDenominator_nat_of_ne u hu i ht hz
    (by norm_num : 0 < (2:ℕ))).sub (memLp_const _)
  have hP := measurable_deformedShiftMinorPhase μ hf i s
  have hWm : Measurable W := hP.mul hXm
  have hWnorm (w : UpperEntries n) : ‖W w‖ = ‖X z w‖ := by
    change ‖deformedShiftMinorPhase μ f i s w*X z w‖ = _
    rw [norm_mul,norm_deformedShiftMinorPhase,one_mul]
  have hW : MemLp W 2 μ := hD.of_le hWm.aestronglyMeasurable (ae_of_all _ fun w => (hWnorm w).le)
  have ha₀ : deformedShiftMeanSchurDenominator u i t q ≠ 0 :=
    norm_pos_iff.mp ((abs_pos.mpr hq).trans_le (abs_im_le_norm_deformedShiftMeanSchurDenominator u i t hq))
  have h := norm_deformedShiftComplexDeletionCovariance_sub_T2_linear_le_of_moments u hu i ht hq
    hW hS hL hFloor hα hβ hp ha₀ hX₄ hX₈ hX₁₆ hY₄ hY₈
  have hWb : Real.sqrt (∫ w, ‖W w‖^2 ∂μ) ≤ α₀ := by
    simp_rw [hWnorm]
    exact (Real.sqrt_le_sqrt hX₂).trans_eq (Real.sqrt_sq hα₀)
  have hB : 0 ≤ B₀ := (norm_nonneg _).trans hB₀
  have hBb : 2*α^2*(2*(‖1+b‖+β))/L ≤ 4*α^2*(B₀+β)/L := by
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add hB₀ le_rfl) (by norm_num)) (by positivity)) hL.le).trans_eq (by ring)
  exact h.trans (mul_le_mul (div_le_div_of_nonneg_right hWb (sq_nonneg _)) (add_le_add le_rfl hBb)
    (by positivity) (by positivity))

/-- The T2 site residuals sum without losing an additional power of
the spectral height, using the outer expected reciprocal Ward average. -/
theorem norm_deformedShift_T2_sumSiteDeletionResidual_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) (t : ℝ) (f : ℝ → ℝ) (s : ℝ)
    (z q : ℂ) {L₀ L b M C : ℝ} (hL₀ : 0 < L₀) (hL : 0 < L) (hb : 0 < b)
    (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hStab : b ≤ ‖1-deformedShiftExpectedSchurResponse u t z‖)
    (hWard : (∑ i, ‖(deformedShiftMeanSchurDenominator u i t z)⁻¹‖^2)/(n : ℝ) ≤ M/L₀)
    (hFloor : ∀ i, L ≤ ‖deformedShiftMeanSchurDenominator u i t q‖) :
    let μ := gaussianFrom u t
    let W (i : Fin n) := deformedShiftT2OuterWeight u t f i s z
    let P (i : Fin n) := deformedShiftComplexDeletionCovariance μ i (W i) q-
      deformedShiftT2LinearDeletion u t i (W i) q
    (∀ i, ‖P i‖ ≤ C/‖deformedShiftMeanSchurDenominator u i t q‖^2) →
    ‖(∑ i, P i/(deformedShiftMeanSchurDenominator u i t z)^2)/
      (1-deformedShiftExpectedSchurResponse u t z)‖ ≤ ((n : ℝ)*M/L₀)*(C/L^2)/b := by
  intro μ W P hSite
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hSum : (∑ i, ‖(deformedShiftMeanSchurDenominator u i t z)⁻¹‖^2) ≤ (n : ℝ)*M/L₀ := by
    exact ((div_le_iff₀ hN).1 hWard).trans_eq (by ring)
  have hTerm (i : Fin n) : ‖P i/(deformedShiftMeanSchurDenominator u i t z)^2‖ ≤
      (C/L^2)*‖(deformedShiftMeanSchurDenominator u i t z)⁻¹‖^2 := by
    rw [norm_div,norm_pow,div_eq_mul_inv,norm_inv,inv_pow]
    exact mul_le_mul_of_nonneg_right ((hSite i).trans
      (div_le_div_of_nonneg_left hC (pow_pos hL _) (pow_le_pow_left₀ hL.le (hFloor i) _))) (by positivity)
  rw [norm_div]
  refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hTerm i))
    (norm_nonneg _)).trans ?_
  rw [← Finset.mul_sum]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSum (by positivity)) (norm_nonneg _)).trans ?_
  exact (div_le_div_of_nonneg_left (by positivity) hb hStab).trans_eq (by ring)

end LevyProbe
