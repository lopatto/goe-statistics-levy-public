module

public import Gaussian.DeformedShiftHolomorphicStability
public import Gaussian.DeformedShiftExpectedDenominatorAverage
public import Gaussian.DeformedShiftNativeDerivativeBounds
public import Gaussian.DeformedShiftResponseMean
import Gaussian.GOEConditioning

/-! Transferring stability and the deterministic derivative response to
the actual ensemble averages in the T1 and T2 loop equation. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- A small measured minor error transfers the physical stability floor
onto the actual ensemble-mean inverse-square denominator. -/
theorem deformedShift_expectedSchurResponse_stability_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0)
    {c K b : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hb : 0 < b) (hb₁ : b ≤ 1)
    (hDensity : c ≤ |(deformedFreeStieltjesComplex u t z).im|)
    (hStable : b ≤ ‖1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z‖)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ y ∈ G, ∀ j : Fin n,
      ‖normalizedMinorResolventTrace y j z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
        K/((n : ℝ)*|z.im|))
    (hErr : K/((n : ℝ)*|z.im|)+2/|z.im| * (gaussianFrom u t).real Gᶜ ≤ b*c/12) :
    b/2 ≤ ‖1-deformedShiftExpectedSchurResponse u t z‖ := by
  let μ := gaussianFrom u t
  let e := K/((n : ℝ)*|z.im|)+2/|z.im| * μ.real Gᶜ
  let Q := deformedShiftExpectedSchurResponse u t z
  let R := (t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z
  have hSmall : e ≤ c/2 := hErr.trans (by nlinarith only [mul_le_mul_of_nonneg_right hb₁ hc.le,hc.le])
  have h := (deformedShift_expectedDenominator_average_le hn u hu ht hz hc hK hDensity hG hLocal hSmall).2
  have hQR : ‖Q-R‖ ≤ 6*(e/c) := by
    simpa only [Q,R,e,deformedShiftExpectedSchurResponse,deformedShiftMeanSchurDenominator,
      Complex.ofReal_div,Complex.ofReal_natCast] using h
  have hDiff : ‖Q-R‖ ≤ b/2 := hQR.trans (by
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hErr hc.le) (by norm_num)).trans_eq ?_
    field_simp [hc.ne'] <;> ring)
  have hTri : ‖1-R‖ ≤ ‖1-Q‖+‖Q-R‖ := by
    rw [show 1-R = (1-Q)+(Q-R) by ring]
    exact norm_add_le _ _
  change b ≤ ‖1-R‖ at hStable
  change b/2 ≤ ‖1-Q‖
  linarith only [hStable,hDiff,hTri]

/-- The actual response mean appearing in the two-height deletion
expansion inherits the physical response plus the scaled minor error. -/
theorem norm_one_add_integral_deformedShiftSchurTraceResponse_le_of_squareTrace_error
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0)
    {b e : ℝ} (hResp : ‖1+(t : ℂ)*deriv (deformedFreeStieltjesComplex u t) z‖ ≤ b)
    (hSquare : (∫ w, ‖normalizedMinorResolventSquareTraceComplex w i z-
      deriv (deformedFreeStieltjesComplex u t) z‖ ∂gaussianFrom u t) ≤ e) :
    let μ := gaussianFrom u t
    ‖1+(∫ w, deformedShiftSchurTraceResponse w i z.re z.im ∂μ)‖ ≤
      b+t*e := by
  intro μ
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let F (w : UpperEntries n) := normalizedMinorResolventSquareTraceComplex w i z
  let d := deriv (deformedFreeStieltjesComplex u t) z
  have hF : Integrable F μ := (integrable_const ((|z.im|⁻¹)^2)).mono'
    (measurable_normalizedMinorResolventSquareTraceComplex i hz).aestronglyMeasurable
    (ae_of_all _ fun w => norm_normalizedMinorResolventSquareTraceComplex_le w i hz)
  have hVar : ‖(∫ w, F w ∂μ)-d‖ ≤ e := by
    have hId : (∫ w, F w-d ∂μ) = (∫ w, F w ∂μ)-d := by
      rw [integral_sub hF (integrable_const _),integral_const,probReal_univ,one_smul]
    rw [← hId]
    exact (norm_integral_le_integral_norm _).trans
      hSquare
  rw [integral_deformedShiftSchurTraceResponse_eq_minorSquareTrace u hu i ht.le hz]
  change ‖1+(t : ℂ)*(∫ w, F w ∂μ)‖ ≤ _
  rw [show 1+(t : ℂ)*(∫ w, F w ∂μ) = (1+(t : ℂ)*d)+(t : ℂ)*((∫ w, F w ∂μ)-d) by ring]
  exact (norm_add_le _ _).trans (add_le_add hResp (by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left hVar ht.le))

/-- The same mean bound when the local square trace comes from the
full half-height Cauchy circle. -/
theorem norm_one_add_integral_deformedShiftSchurTraceResponse_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0)
    {K b : ℝ} (hK : 0 ≤ K)
    (hResp : ‖1+(t : ℂ)*deriv (deformedFreeStieltjesComplex u t) z‖ ≤ b)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ∀ v ∈ Metric.sphere z (|z.im|/2),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    let μ := gaussianFrom u t
    ‖1+(∫ w, deformedShiftSchurTraceResponse w i z.re z.im ∂μ)‖ ≤
      b+t*(4*K/((n : ℝ)*|z.im|^2)+(5/|z.im|^2)*μ.real Gᶜ) := by
  exact norm_one_add_integral_deformedShiftSchurTraceResponse_le_of_squareTrace_error u hu i ht hz hResp
    (integral_norm_normalizedMinorResolventSquareTraceComplex_sub_freeDeriv_le u i ht hz hK hG hLocal)

end LevyProbe
