module

public import Gaussian.DeformedShiftDenominatorVariance
public import Gaussian.DeformedShiftResponseReferenceMoment
public import Gaussian.DeformedShiftNonrealTraceResponse
public import Gaussian.ShiftSchurRatioSecondMoment
import Gaussian.SchurWickBilinearScaled

/-! Actual full-minus-cavity spectral trace fluctuation from the native
denominator and response estimates. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace LevyProbe

/-- For the actual Gaussian deletion, reusable entry moments combine
through the exact Schur ratio and the measured denominator floor. -/
theorem integral_norm_sq_centered_deformedShift_deletionTrace_le_of_entry_moments
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0)
    {H : Set (UpperEntries n)} (hH : MeasurableSet H)
    {L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (hStable : ‖1+(t : ℂ)*deriv (deformedFreeStieltjesComplex u t) z‖ ≤ C)
    (hMean : L ≤ ‖∫ w, deformedShiftSchurDenominator w i z.re z.im ∂gaussianFrom u t‖)
    (hFloor : ∀ w ∈ H, L ≤ ‖deformedShiftSchurDenominator w i z.re z.im‖)
    {aVar bVar : ℝ}
    (hAvar : (∫ w, ‖deformedShiftSchurDenominator w i z.re z.im -
      (∫ v, deformedShiftSchurDenominator v i z.re z.im ∂gaussianFrom u t)‖^2 ∂gaussianFrom u t) ≤ aVar)
    (hBvar : (∫ w, ‖deformedShiftSchurTraceResponse w i z.re z.im -
      (t : ℂ)*deriv (deformedFreeStieltjesComplex u t) z‖^2 ∂gaussianFrom u t) ≤ bVar) :
    let μ := gaussianFrom u t
    let a := |z.im|
    let D (w : UpperEntries n) := (n : ℂ)*
      (traceResolvent w z.re z.im-normalizedMinorResolventTrace w i z.re z.im)
    (∫ w, ‖D w-(∫ v, D v ∂μ)‖^2 ∂μ) ≤
      (2/L^2)*bVar+(2*C^2/L^4)*aVar+(2/a+C/L)^2*μ.real Hᶜ := by
  intro μ a D
  let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
  let B (w : UpperEntries n) := deformedShiftSchurTraceResponse w i z.re z.im
  let a₀ := ∫ w, A w ∂μ
  let b₀ := (t : ℂ)*deriv (deformedFreeStieltjesComplex u t) z
  let RG (w : UpperEntries n) := (1+B w)/A w
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  let J := {j : Fin n // j ≠ i}
  let R (w : UpperEntries n) := minorResolvent w i z.re z.im
  have hR (j k : J) : Measurable (fun w => (R w*R w) j k) := by
    simp only [R,Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun l _ =>
      (measurable_minorResolvent_apply i j l z.re hz).mul (measurable_minorResolvent_apply i l k z.re hz)
  have hAm : Measurable A :=
    ((continuous_resolventEntry i i z.re z.im hz).measurable.inv).neg
  have hBm : Measurable B := by
    simp only [B,deformedShiftSchurTraceResponse_eq_realRowQuadraticForm_of_ne _ i z.re hz]
    simpa only [Complex.ofReal_zero,zero_mul,sub_zero] using
      measurable_centeredGaussianRowForm (fun w => R w*R w) (fun w j => symmetricFill w j i) 0 hR
        (fun j => measurable_pi_apply (rowUpperIndex j.val i))
  have hA₂ : MemLp A 2 μ := memLp_deformedShiftSchurDenominator_of_ne u hu i ht.le hz
  have hB₂ : MemLp B 2 μ := memLp_deformedShiftSchurTraceResponse_of_ne u hu i ht.le hz
  have hAi₂ : MemLp (fun w => A w-a₀) 2 μ := hA₂.sub (memLp_const a₀)
  have hBi₂ : MemLp (fun w => B w-b₀) 2 μ := hB₂.sub (memLp_const b₀)
  have hAi := hAi₂.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hBi := hBi₂.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hRank (w : UpperEntries n) : ‖RG w‖ ≤ 2/a := norm_deformedShiftSchurTraceRatio_le w i z.re hz
  have hBound := integral_norm_sq_centered_schurRatio_le_of_good (μ := μ) hAm hBm a₀ b₀ hL hC
    (by positivity : 0 ≤ 2/a) hMean hStable hH hFloor hRank hAi hBi
  have hEq (w : UpperEntries n) : D w = -RG w := by
    change (n : ℂ)*(traceResolvent w z.re z.im-normalizedMinorResolventTrace w i z.re z.im) = _
    rw [traceResolvent_sub_normalizedMinor_eq_schurTraceResponse_of_ne w i z.re hz]
    have hInv := inv_deformedShiftSchurDenominator_eq_neg_diagonalResolvent w i z.re z.im
    simp only [RG,A,B,div_eq_mul_inv,hInv]
    ring
  simp_rw [hEq,integral_neg,neg_sub_neg]
  have hNorm (w : UpperEntries n) : ‖(∫ v, RG v ∂μ)-RG w‖ = ‖RG w-(∫ v, RG v ∂μ)‖ :=
    norm_sub_rev _ _
  simp_rw [hNorm]
  exact hBound.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hBvar (by positivity))
    (mul_le_mul_of_nonneg_left hAvar (by positivity))) le_rfl)

/-- The two actual native moments, deterministic stability and measured
denominator floor bound the centered spectral deletion trace. -/
theorem integral_norm_sq_centered_deformedShift_deletionTrace_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0)
    {K : ℝ} (hK : 0 ≤ K) {G H : Set (UpperEntries n)} (hG : MeasurableSet G) (hH : MeasurableSet H)
    (hLocal : ∀ w ∈ G, ∀ v ∈ insert z (Metric.sphere z (|z.im|/2)),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|))
    {L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (hStable : ‖1+(t : ℂ)*deriv (deformedFreeStieltjesComplex u t) z‖ ≤ C)
    (hMean : L ≤ ‖∫ w, deformedShiftSchurDenominator w i z.re z.im ∂gaussianFrom u t‖)
    (hFloor : ∀ w ∈ H, L ≤ ‖deformedShiftSchurDenominator w i z.re z.im‖) :
    let μ := gaussianFrom u t
    let a := |z.im|
    let p := μ.real Gᶜ
    let Q (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ z.re z.im
    let D (w : UpperEntries n) := (n : ℂ)*
      (traceResolvent w z.re z.im-normalizedMinorResolventTrace w i z.re z.im)
    let aVar := 3*(t^2*((K/((n : ℝ)*a))^2+(2/a)^2*p)+2*t/(n : ℝ)+(∫ w, ‖Q w‖^2 ∂μ))
    let bVar := (4*t^2/((n : ℝ)*a^3))*(∫ w, |(normalizedMinorResolventTrace w i z.re z.im).im| ∂μ) +
      2*t^2*((4*K/((n : ℝ)*a^2))^2+(5/a^2)^2*p)+(t*(4*K/((n : ℝ)*a^2)+(5/a^2)*p))^2
    (∫ w, ‖D w-(∫ v, D v ∂μ)‖^2 ∂μ) ≤
      (2/L^2)*bVar+(2*C^2/L^4)*aVar+(2/a+C/L)^2*μ.real Hᶜ := by
  intro μ a p Q D aVar bVar
  exact integral_norm_sq_centered_deformedShift_deletionTrace_le_of_entry_moments u hu i ht hz
    hH hL hC hStable hMean hFloor
    (integral_norm_sq_centered_deformedShiftSchurDenominator_le u hu i ht.le hz hK hG
      (fun w hw => hLocal w hw z (mem_insert _ _)))
    (integral_norm_sq_deformedShiftSchurTraceResponse_sub_freeDeriv_le u hu i ht hz hK hG
      (fun w hw v hv => hLocal w hw v (mem_insert_of_mem _ hv)))

end LevyProbe
