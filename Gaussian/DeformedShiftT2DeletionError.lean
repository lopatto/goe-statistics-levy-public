module

public import Gaussian.DeformedShiftT2DeletionExpansion
public import Gaussian.ShiftCenteredCauchySchwarz
public import Gaussian.ShiftReciprocalSecondMoment
import Gaussian.GOEConditioning

/-! Exact square-mean bound for the two mixed Schur residuals in T2. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace LevyProbe

/-- The genuine row response is measurable on either nonreal spectral
half-plane. -/
theorem measurable_deformedShiftSchurTraceResponse_of_ne
    {n : ℕ} (i : Fin n) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Measurable (fun w => deformedShiftSchurTraceResponse w i E η) := by
  let J := {j : Fin n // j ≠ i}
  let R (w : UpperEntries n) := minorResolvent w i E η
  let D (w : UpperEntries n) := R w*R w
  have hR (j k : J) : Measurable (fun w => R w j k) := measurable_minorResolvent_apply i j k E hη
  have hD (j k : J) : Measurable (fun w => D w j k) := by
    simp only [D,Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun l _ => (hR j l).mul (hR l k)
  simp_rw [deformedShiftSchurTraceResponse_eq_realRowQuadraticForm_of_ne _ i E hη]
  simp only [realRowQuadraticForm,dotProduct,Matrix.mulVec]
  have hP (j : J) : Measurable (fun w => (symmetricFill w j i : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_pi_apply (rowUpperIndex j.val i))
  refine Finset.measurable_fun_sum _ fun j _ => (hP j).mul ?_
  exact Finset.measurable_fun_sum _ fun k _ => (hD j k).mul (hP k)

/-- Both mixed residuals of the genuine two-height deletion expansion
are controlled by the actual measured Schur denominator floor. -/
theorem norm_deformedShiftComplexDeletionCovariance_sub_T2_linear_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0)
    {W : UpperEntries n → ℂ} (hW : MemLp W 2 (gaussianFrom u t))
    {S : Set (UpperEntries n)} (hS : MeasurableSet S) {L : ℝ} (hL : 0 < L)
    (hFloor : ∀ w ∈ S, L ≤ ‖deformedShiftSchurDenominator w i z.re z.im‖) :
    let μ := gaussianFrom u t
    let a := |z.im|
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let B (w : UpperEntries n) := deformedShiftSchurTraceResponse w i z.re z.im
    let a₀ := ∫ w, A w ∂μ
    let b := ∫ w, B w ∂μ
    let X (w : UpperEntries n) := A w-a₀
    let Y (w : UpperEntries n) := B w-b
    let U (w : UpperEntries n) := X w*Y w
    let F (w : UpperEntries n) := X w^2*(1+B w)
    a₀ ≠ 0 →
    ‖deformedShiftComplexDeletionCovariance μ i W z-
      (-(∫ w, W w*Y w ∂μ)/a₀+(1+b)/(a₀^2)*(∫ w, W w*X w ∂μ))‖ ≤
      Real.sqrt (∫ w, ‖W w‖^2 ∂μ)/‖a₀‖^2*
        (Real.sqrt (∫ w, ‖U w‖^2 ∂μ)+
         Real.sqrt ((∫ w, ‖F w‖^2 ∂μ)/L^2+
           Real.sqrt (∫ w, ‖F w‖^4 ∂μ)*Real.sqrt (μ.real Sᶜ)/a^2)) := by
  intro μ a A B a₀ b X Y U F ha₀
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let _ : ENNReal.HolderTriple 16 16 8 := .of_toReal (by norm_num [Real.holderTriple_iff])
  let _ : ENNReal.HolderTriple 8 8 4 := .of_toReal (by norm_num [Real.holderTriple_iff])
  let _ : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have ha : 0 < a := abs_pos.mpr hz
  have hAm : Measurable A := ((continuous_resolventEntry i i z.re z.im hz).measurable.inv).neg
  have hBm : Measurable B := measurable_deformedShiftSchurTraceResponse_of_ne i z.re hz
  have hFm : Measurable F := ((hAm.sub_const a₀).pow_const 2).mul (hBm.const_add 1)
  have hX {k : ℕ} (hk : 0 < k) : MemLp X k μ :=
    (memLp_deformedShiftSchurDenominator_nat_of_ne u hu i ht hz hk).sub (memLp_const a₀)
  have hB {k : ℕ} (hk : 0 < k) : MemLp B k μ :=
    memLp_deformedShiftSchurTraceResponse_nat_of_ne u hu i ht hz hk
  have hX₈ : MemLp X 8 μ := hX (by decide : 0 < (8:ℕ))
  have hX₁₆ : MemLp X 16 μ := hX (by decide : 0 < (16:ℕ))
  have hB₄ : MemLp B 4 μ := hB (by decide : 0 < (4:ℕ))
  have hB₈ : MemLp B 8 μ := hB (by decide : 0 < (8:ℕ))
  have hU : MemLp U 2 μ :=
    (hX (by decide : 0 < (4:ℕ))).fun_mul (hB₄.sub (memLp_const b))
  have hXX₄ : MemLp (fun w => X w^2) 4 μ := by
    simpa only [pow_two] using hX₈.fun_mul hX₈ (r := 4)
  have hXX₈ : MemLp (fun w => X w^2) 8 μ := by
    simpa only [pow_two] using hX₁₆.fun_mul hX₁₆ (r := 8)
  have hF₂ : MemLp F 2 μ := hXX₄.fun_mul ((memLp_const (1:ℂ)).add hB₄)
  have hF₄ : MemLp F 4 μ := hXX₈.fun_mul ((memLp_const (1:ℂ)).add hB₈)
  obtain ⟨hV,hVb⟩ := memLp_and_integral_norm_sq_div_le_of_good_event hFm hAm
    (by simpa only [Nat.cast_ofNat] using hF₂.integrable_norm_pow')
    (by simpa only [Nat.cast_ofNat] using hF₄.integrable_norm_pow')
    ha hL (fun w => abs_height_le_norm_deformedShiftSchurDenominator w i z.re hz) hS hFloor
  let V (w : UpperEntries n) := F w/A w
  let Y₀ := -(∫ w, W w*Y w ∂μ)/a₀+(1+b)/(a₀^2)*(∫ w, W w*X w ∂μ)
  let U₀ := ∫ w, W w*(U w-(∫ v, U v ∂μ)) ∂μ
  let V₀ := ∫ w, W w*(V w-(∫ v, V v ∂μ)) ∂μ
  have hE := deformedShiftComplexDeletionCovariance_eq_T2_expansion u hu i ht hz hW ha₀
  change deformedShiftComplexDeletionCovariance μ i W z = Y₀+U₀/a₀^2-V₀/a₀^2 at hE
  change ‖deformedShiftComplexDeletionCovariance μ i W z-Y₀‖ ≤ _
  rw [hE,show Y₀+U₀/a₀^2-V₀/a₀^2-Y₀ = (U₀-V₀)/a₀^2 by ring,norm_div,norm_pow]
  have hC := norm_integral_mul_sub_mean_le_sqrt_secondMoments hW hU
  have hQ := (norm_integral_mul_sub_mean_le_sqrt_secondMoments (U := V) hW hV).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVb) (Real.sqrt_nonneg _))
  refine (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hC hQ))
    (sq_nonneg ‖a₀‖)).trans_eq ?_
  ring

end LevyProbe
