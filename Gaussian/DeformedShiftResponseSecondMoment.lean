module

public import Gaussian.DeformedShiftResponseWard
public import Gaussian.DeformedShiftNativeDensity
public import Gaussian.DeformedShiftResponseMean
public import Gaussian.ShiftCenteredSecondMoment

/-! The ensemble-centered LSY deletion response satisfies the original Ward scale. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace LevyProbe

/-- The response centered at its actual ensemble mean has Ward variance,
plus the square of the native cavity derivative error and its bad-event cap. -/
theorem integral_norm_sq_centered_deformedShiftSchurTraceResponse_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0) {K : ℝ} (hK : 0 ≤ K)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ∀ v ∈ Metric.sphere z (|z.im|/2),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    let μ := gaussianFrom u t
    let B (w : UpperEntries n) := deformedShiftSchurTraceResponse w i z.re z.im
    let a := |z.im|
    (∫ w, ‖B w-(∫ v, B v ∂μ)‖^2 ∂μ) ≤
      (4*t^2/((n : ℝ)*a^3)) * (∫ w, |(normalizedMinorResolventTrace w i z.re z.im).im| ∂μ)
        + 2*t^2*((4*K/((n : ℝ)*a^2))^2+(5/a^2)^2*μ.real Gᶜ) := by
  intro μ B a
  let Q (w : UpperEntries n) := deformedShiftSchurTraceResponseCentered w i t z.re z.im
  let S (w : UpperEntries n) := normalizedMinorResolventSquareTraceComplex w i z
  let Y (w : UpperEntries n) := S w-(∫ v, S v ∂μ)
  let m := deriv (deformedFreeStieltjesComplex u t) z
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have hN := Nat.zero_lt_of_lt i.isLt
  have ha : 0 < a := abs_pos.mpr hz
  have hS : Measurable S := measurable_normalizedMinorResolventSquareTraceComplex i hz
  have hSB (w : UpperEntries n) : ‖S w‖ ≤ a⁻¹^2 := norm_normalizedMinorResolventSquareTraceComplex_le w i hz
  have hS₂ : MemLp S 2 μ := (memLp_const (a⁻¹^2 : ℝ)).of_le hS.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hSB w)
  have hQ₂ : MemLp Q 2 μ := memLp_deformedShiftSchurTraceResponseCentered_of_ne u hu i ht.le z.re hz
  have hY₂ : MemLp Y 2 μ := hS₂.sub (memLp_const _)
  have hY (w : UpperEntries n) : ‖S w-m‖ ≤ 5/a^2 := by
    refine (norm_sub_le _ _).trans ((add_le_add (hSB w)
      (norm_deriv_deformedFreeStieltjesComplex_le hN u ht hz)).trans_eq ?_)
    change a⁻¹^2+4/a^2=5/a^2
    field_simp [ha.ne']
    norm_num
  have hYM : (∫ w, ‖Y w‖^2 ∂μ) ≤ (4*K/((n : ℝ)*a^2))^2+(5/a^2)^2*μ.real Gᶜ :=
    integral_norm_sq_sub_mean_le_of_good_event (μ := μ) hS m hG (by positivity)
      (fun w hw => norm_normalizedMinorResolventSquareTraceComplex_sub_freeDeriv_le u w i ht hz hK (hLocal w hw)) hY
  have hQM := integral_norm_sq_deformedShiftSchurTraceResponseCentered_le_of_ne u hu i ht.le hz
    (integrable_abs_im_normalizedMinorResolventTrace u i t hz)
  have hB (w : UpperEntries n) : B w-(∫ v, B v ∂μ) = Q w+(t : ℂ)*Y w := by
    change deformedShiftSchurTraceResponse w i z.re z.im -
      (∫ v, deformedShiftSchurTraceResponse v i z.re z.im ∂gaussianFrom u t) = _
    rw [integral_deformedShiftSchurTraceResponse_eq_minorSquareTrace u hu i ht.le hz]
    simp only [Q,Y,S,deformedShiftSchurTraceResponseCentered,normalizedMinorResolventSquareTraceComplex,
      Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  have hPt (w : UpperEntries n) : ‖B w-(∫ v, B v ∂μ)‖^2 ≤
      2*‖Q w‖^2+2*t^2*‖Y w‖^2 := by
    rw [hB]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
    nlinarith only [sq_nonneg (‖Q w‖-t*‖Y w‖)]
  have hiQ := hQ₂.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hiY := hY₂.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hiR := (hiQ.const_mul (2:ℝ)).add (hiY.const_mul (2*t^2))
  have hB₂ : MemLp (fun w => B w-(∫ v, B v ∂μ)) 2 μ := by
    have h := hQ₂.add (hY₂.const_mul (t : ℂ))
    convert h using 1
    funext w
    exact hB w
  calc
    _ ≤ ∫ w, 2*‖Q w‖^2+2*t^2*‖Y w‖^2 ∂μ :=
      integral_mono (hB₂.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)) hiR hPt
    _ = 2*(∫ w, ‖Q w‖^2 ∂μ)+2*t^2*(∫ w, ‖Y w‖^2 ∂μ) := by
      rw [integral_add (hiQ.const_mul (2:ℝ)) (hiY.const_mul (2*t^2))]
      simp only [integral_const_mul]
    _ ≤ _ := by
      refine (add_le_add (mul_le_mul_of_nonneg_left hQM (by norm_num))
        (mul_le_mul_of_nonneg_left hYM (by positivity))).trans_eq ?_
      change 2*((2*t^2/((n : ℝ)*a^3)) * (∫ w, |(normalizedMinorResolventTrace w i z.re z.im).im| ∂μ)) + _ = _
      ring

end LevyProbe
