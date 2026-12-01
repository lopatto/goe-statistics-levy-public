module

public import Gaussian.DeformedShiftResponseSecondMoment

/-! The LSY cavity response second moment about its deterministic free derivative. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace LevyProbe

/-- The actual deletion response is square integrable under the Gaussian
deformation at either nonreal height. -/
theorem memLp_deformedShiftSchurTraceResponse_of_ne
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0) :
    MemLp (fun w => deformedShiftSchurTraceResponse w i z.re z.im) 2 (gaussianFrom u t) := by
  let μ := gaussianFrom u t
  let Q (w : UpperEntries n) := deformedShiftSchurTraceResponseCentered w i t z.re z.im
  let S (w : UpperEntries n) := normalizedMinorResolventSquareTraceComplex w i z
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have hS : MemLp S 2 μ := (memLp_const ((|z.im|⁻¹)^2 : ℝ)).of_le
    (measurable_normalizedMinorResolventSquareTraceComplex i hz).aestronglyMeasurable
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_normalizedMinorResolventSquareTraceComplex_le w i hz)
  have hQ : MemLp Q 2 μ := memLp_deformedShiftSchurTraceResponseCentered_of_ne u hu i ht z.re hz
  have hEq (w : UpperEntries n) :
      deformedShiftSchurTraceResponse w i z.re z.im = Q w+(t : ℂ)*S w := by
    simp only [Q,S,deformedShiftSchurTraceResponseCentered,normalizedMinorResolventSquareTraceComplex,
      Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  exact (memLp_congr_ae (ae_of_all _ hEq)).2 (hQ.add (hS.const_mul (t : ℂ)))

/-- The response relative to the true free-convolution derivative has
the centered Ward variance plus the explicit square of its mean error. -/
theorem integral_norm_sq_deformedShiftSchurTraceResponse_sub_freeDeriv_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0) {K : ℝ} (hK : 0 ≤ K)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ∀ v ∈ Metric.sphere z (|z.im|/2),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    let μ := gaussianFrom u t
    let B (w : UpperEntries n) := deformedShiftSchurTraceResponse w i z.re z.im
    let L := (t : ℂ)*deriv (deformedFreeStieltjesComplex u t) z
    let a := |z.im|
    let p := μ.real Gᶜ
    (∫ w, ‖B w-L‖^2 ∂μ) ≤
      (4*t^2/((n : ℝ)*a^3)) * (∫ w, |(normalizedMinorResolventTrace w i z.re z.im).im| ∂μ)
        + 2*t^2*((4*K/((n : ℝ)*a^2))^2+(5/a^2)^2*p)
        + (t*(4*K/((n : ℝ)*a^2)+(5/a^2)*p))^2 := by
  intro μ B L a p
  let Y (w : UpperEntries n) := B w-L
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have hB₂ : MemLp B 2 μ := memLp_deformedShiftSchurTraceResponse_of_ne u hu i ht.le hz
  have hY₂ : MemLp Y 2 μ := hB₂.sub (memLp_const L)
  have hMean : (∫ w, Y w ∂μ) = (∫ w, B w ∂μ)-L := by
    unfold Y
    rw [integral_sub (hB₂.integrable (by norm_num)) (integrable_const _),integral_const,probReal_univ,one_smul]
  have hEq (w : UpperEntries n) : Y w-(∫ v, Y v ∂μ) = B w-(∫ v, B v ∂μ) := by
    rw [hMean]
    dsimp only [Y]
    ring
  have h := integral_norm_sq_sub_mean_eq_sub_norm_sq hY₂
  simp only [hEq] at h
  simp only [hMean,Y] at h
  have hc := integral_norm_sq_centered_deformedShiftSchurTraceResponse_le u hu i ht hz hK hG hLocal
  have hm := norm_integral_deformedShiftSchurTraceResponse_sub_freeDeriv_le u hu i ht hz hK hG hLocal
  have he : (∫ w, ‖B w-L‖^2 ∂μ) =
      (∫ w, ‖B w-(∫ v, B v ∂μ)‖^2 ∂μ)+‖(∫ w, B w ∂μ)-L‖^2 := by
    change _ = _
    linarith only [h]
  rw [he]
  exact add_le_add hc (pow_le_pow_left₀ (norm_nonneg _) hm 2)

end LevyProbe
