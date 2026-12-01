module

public import Gaussian.DeformedShiftDenominatorSecondMoment
public import Gaussian.DeformedShiftDenominatorApproximation
public import Gaussian.DeformedShiftNativeDerivativeBounds
public import Gaussian.ShiftCenteredSecondMoment

/-! The centered phase cancels both constant Wick terms in LSY v4 (6.60). -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace LevyProbe

/-- With a centered bounded minor tilt, the nonconjugated square contributes
only the square of the centered minor mean and the deviation of its derivative
from the free-convolution derivative. This gives the quadratic scale in (6.61). -/
theorem norm_integral_mul_sq_centered_deformedShiftSchurDenominator_le_of_squareTrace_error
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 0 < z.im)
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : ∀ w, ‖T w‖ ≤ C)
    (hCenter : (∫ w, T (zeroSites w {i}) ∂gaussianFrom u t) = 0)
    {K : ℝ} (hK : 0 ≤ K) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G,
      ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
        K/((n : ℝ)*z.im))
    {ν : ℝ} (hSquare : (∫ w, ‖normalizedMinorResolventSquareTraceComplex w i z-
      deriv (deformedFreeStieltjesComplex u t) z‖ ∂gaussianFrom u t) ≤ ν) :
    let μ := gaussianFrom u t
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let a := z.im
    let p := μ.real Gᶜ
    ‖∫ w, T (zeroSites w {i})*(A w-(∫ v, A v ∂μ))^2 ∂μ‖ ≤
      C*t^2*((K/((n : ℝ)*a))^2+(2/a)^2*p) +
      C*(2*t^2/(n : ℝ))*ν := by
  intro μ A a p
  let W (w : UpperEntries n) := T (zeroSites w {i})
  let M (w : UpperEntries n) := normalizedMinorResolventTrace w i z.re z.im
  let Y (w : UpperEntries n) := M w-(∫ v, M v ∂μ)
  let R (w : UpperEntries n) := minorResolvent w i z.re z.im
  let S (w : UpperEntries n) := normalizedMinorResolventSquareTraceComplex w i z
  let F := deformedFreeStieltjesComplex u t
  let L := deriv F z
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have hn := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hNc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC u)
  have hWm : Measurable W := hT.comp (measurable_zeroSites {i})
  have hW (w : UpperEntries n) : ‖W w‖ ≤ C := hC _
  have hWi : Integrable W μ := (integrable_const C).mono' hWm.aestronglyMeasurable (ae_of_all _ hW)
  have hM : Measurable M := measurable_normalizedMinorResolventTrace i z.re hz.ne'
  have hMcap (w : UpperEntries n) : ‖M w‖ ≤ a⁻¹ :=
    norm_normalizedMinorResolventTrace_le_inv_height w i z.re z.im hz
  have hM₂ : MemLp M 2 μ := (memLp_const (a⁻¹ : ℝ)).of_le hM.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (by positivity)]; exact hMcap w)
  have hY₂ : MemLp Y 2 μ := hM₂.sub (memLp_const _)
  have hMglob (w : UpperEntries n) : ‖M w-F z‖ ≤ 2/a := by
    have hF := norm_deformedFreeStieltjesComplex_le_inv_abs_height hn u ht.le hz.ne'
    rw [abs_of_pos hz] at hF
    refine (norm_sub_le _ _).trans ((add_le_add (hMcap w) hF).trans_eq ?_)
    change a⁻¹+a⁻¹ = 2/a
    ring
  have hYm : (∫ w, ‖Y w‖^2 ∂μ) ≤ (K/((n : ℝ)*a))^2+(2/a)^2*p :=
    integral_norm_sq_sub_mean_le_of_good_event (μ := μ) hM (F z) hG (by positivity)
      hLocal hMglob
  have hYint := hY₂.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hFirst : ‖∫ w, W w*((t : ℂ)*Y w)^2 ∂μ‖ ≤ C*t^2*((K/((n : ℝ)*a))^2+(2/a)^2*p) := by
    refine (norm_integral_le_of_norm_le (hYint.const_mul (C*t^2)) (ae_of_all _ fun w => ?_)).trans ?_
    · rw [norm_mul,norm_pow,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg ht.le]
      exact (mul_le_mul_of_nonneg_right (hW w) (by positivity)).trans_eq (by ring)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hYm (by positivity)
  have hSm : Measurable S := measurable_normalizedMinorResolventSquareTraceComplex i hz.ne'
  have hSi : Integrable S μ := (integrable_const ((|z.im|⁻¹)^2)).mono'
    hSm.aestronglyMeasurable (ae_of_all _ fun w => norm_normalizedMinorResolventSquareTraceComplex_le w i hz.ne')
  have hSplit : (∫ w, W w*(S w-L) ∂μ) = ∫ w, W w*S w ∂μ := by
    simp only [mul_sub]
    rw [integral_sub (hSi.bdd_mul hWm.aestronglyMeasurable (ae_of_all _ hW)) (hWi.mul_const _),
      integral_mul_const]
    change _-((∫ w, W w ∂μ)*L) = _
    rw [show (∫ w, W w ∂μ) = 0 from hCenter,zero_mul,sub_zero]
  have hSecond : ‖∫ w, W w*S w ∂μ‖ ≤ C*ν := by
    rw [← hSplit]
    refine (norm_integral_le_of_norm_le ((hSi.sub (integrable_const L)).norm.const_mul C)
      (ae_of_all _ fun w => ?_)).trans ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hW w) (norm_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hSquare hC₀
  have hExact := integral_mul_sq_centered_deformedShiftSchurDenominator u hu i ht.le z.re hz T hT hC
  dsimp only at hExact
  rw [hCenter,mul_zero,add_zero] at hExact
  have hFactor (w : UpperEntries n) : W w*(R w*R w).trace = (n : ℂ)*(W w*S w) := by
    simp only [S,R,normalizedMinorResolventSquareTraceComplex]
    field_simp [hNc]
  have hId : (∫ w, W w*(A w-(∫ v, A v ∂μ))^2 ∂μ) =
      (∫ w, W w*((t : ℂ)*Y w)^2 ∂μ) + (2*(t : ℂ)^2/(n : ℂ))*(∫ w, W w*S w ∂μ) := by
    calc
      _ = (∫ w, W w*((t : ℂ)*Y w)^2 ∂μ) +
          2*((t/(n : ℝ) : ℝ) : ℂ)^2*(∫ w, W w*(R w*R w).trace ∂μ) := hExact
      _ = _ := by
        simp_rw [hFactor,integral_const_mul,Complex.ofReal_div,Complex.ofReal_natCast]
        apply congrArg (fun v => (∫ w, W w*((t : ℂ)*Y w)^2 ∂μ)+v)
        field_simp [hNc]
  change ‖∫ w, W w*(A w-(∫ v, A v ∂μ))^2 ∂μ‖ ≤ _
  rw [hId]
  refine (norm_add_le _ _).trans (add_le_add hFirst ?_)
  rw [norm_mul,norm_div,norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg ht.le,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left hSecond (by positivity)).trans_eq (by ring)

/-- The half-height local-law circle supplies the quoted LSY quadratic
error within a region that contains this circle. -/
theorem norm_integral_mul_sq_centered_deformedShiftSchurDenominator_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 0 < z.im)
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : ∀ w, ‖T w‖ ≤ C)
    (hCenter : (∫ w, T (zeroSites w {i}) ∂gaussianFrom u t) = 0)
    {K : ℝ} (hK : 0 ≤ K) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ∀ v ∈ insert z (Metric.sphere z (z.im/2)),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    let μ := gaussianFrom u t
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let a := z.im
    let p := μ.real Gᶜ
    ‖∫ w, T (zeroSites w {i})*(A w-(∫ v, A v ∂μ))^2 ∂μ‖ ≤
      C*t^2*((K/((n : ℝ)*a))^2+(2/a)^2*p) +
      C*(2*t^2/(n : ℝ))*(4*K/((n : ℝ)*a^2)+(5/a^2)*p) := by
  have h := integral_norm_normalizedMinorResolventSquareTraceComplex_sub_freeDeriv_le u i ht hz.ne' hK hG
    (fun w hw v hv => hLocal w hw v (Set.mem_insert_of_mem _ (by simpa only [abs_of_pos hz] using hv)))
  rw [abs_of_pos hz] at h
  exact norm_integral_mul_sq_centered_deformedShiftSchurDenominator_le_of_squareTrace_error
    u hu i ht hz T hT hC hCenter hK hG
    (fun w hw => by simpa only [abs_of_pos hz] using hLocal w hw z (Set.mem_insert _ _)) h

end LevyProbe
