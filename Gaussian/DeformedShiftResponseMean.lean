module

public import Gaussian.DeformedShiftNativeDerivativeBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The exact Gaussian mean of the LSY deletion response and its local-law approximation. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace LevyProbe

/-- At either nonreal height, averaging the deletion response leaves the
deformation time times the normalized squared cavity trace. -/
theorem integral_deformedShiftSchurTraceResponse_eq_minorSquareTrace
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0) :
    (∫ w, deformedShiftSchurTraceResponse w i z.re z.im ∂gaussianFrom u t) =
      (t : ℂ)*(∫ w, normalizedMinorResolventSquareTraceComplex w i z ∂gaussianFrom u t) := by
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  let J := {j : Fin n // j ≠ i}
  let G (w : UpperEntries n) := minorResolvent w i z.re z.im
  let A (w : UpperEntries n) := G w*G w
  let Q (w : UpperEntries n) := deformedShiftSchurTraceResponseCentered w i t z.re z.im
  let S (w : UpperEntries n) := normalizedMinorResolventSquareTraceComplex w i z
  have hQ₂ : MemLp Q 2 μ := memLp_deformedShiftSchurTraceResponseCentered_of_ne u hu i ht z.re hz
  have hQI := hQ₂.integrable (by norm_num)
  have hS : Integrable S μ := (integrable_const ((|z.im|⁻¹)^2)).mono'
    (measurable_normalizedMinorResolventSquareTraceComplex i hz).aestronglyMeasurable
    (ae_of_all _ fun w => norm_normalizedMinorResolventSquareTraceComplex_le w i hz)
  have hA (j k : J) : Measurable (fun w => A w j k) := by
    simp only [A,Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun l _ =>
      (measurable_minorResolvent_apply i j l z.re hz).mul (measurable_minorResolvent_apply i l k z.re hz)
  have hEq (w : UpperEntries n) :
      realRowQuadraticForm (A (zeroSites w {i})) (fun j => symmetricFill w i j) -
        ((t/(n : ℝ) : ℝ) : ℂ)*(A (zeroSites w {i})).trace = Q w := by
    have hRow : (fun j : J => symmetricFill w i j) = fun j : J => symmetricFill w j i := by
      funext j
      simp only [symmetricFill,min_comm,max_comm]
    rw [hRow]
    simp only [A,G,Q,minorResolvent_zeroSites_singleton,deformedShiftSchurTraceResponseCentered,
      deformedShiftSchurTraceResponse_eq_realRowQuadraticForm_of_ne _ i z.re hz]
    rfl
  have hZero : (∫ w, Q w ∂μ) = 0 := by
    have h := integral_mul_gaussianMinorRowCentered_eq_zero u hu i ht A hA (fun _ => 1) measurable_const
    dsimp only at h
    simp only [hEq,one_mul] at h
    exact h hQI
  have he (w : UpperEntries n) : deformedShiftSchurTraceResponse w i z.re z.im = Q w+(t : ℂ)*S w := by
    simp only [Q,S,deformedShiftSchurTraceResponseCentered,normalizedMinorResolventSquareTraceComplex,
      Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  simp_rw [he]
  rw [integral_add hQI (hS.const_mul (t : ℂ)),hZero,zero_add,integral_const_mul]

/-- Cauchy differentiation and Gaussian conditioning give the expected
response approximation of LSY v4 (6.32) on the native local-law event. -/
theorem norm_integral_deformedShiftSchurTraceResponse_sub_freeDeriv_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0)
    {K : ℝ} (hK : 0 ≤ K) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ∀ v ∈ Metric.sphere z (|z.im|/2),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    ‖(∫ w, deformedShiftSchurTraceResponse w i z.re z.im ∂gaussianFrom u t) -
      (t : ℂ)*deriv (deformedFreeStieltjesComplex u t) z‖ ≤
      t*(4*K/((n : ℝ)*|z.im|^2) + (5/|z.im|^2)*(gaussianFrom u t).real Gᶜ) := by
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  let S (w : UpperEntries n) := normalizedMinorResolventSquareTraceComplex w i z
  let L := deriv (deformedFreeStieltjesComplex u t) z
  have hS : Integrable S μ := (integrable_const ((|z.im|⁻¹)^2)).mono'
    (measurable_normalizedMinorResolventSquareTraceComplex i hz).aestronglyMeasurable
    (ae_of_all _ fun w => norm_normalizedMinorResolventSquareTraceComplex_le w i hz)
  have hI : (∫ w, S w ∂μ)-L = ∫ w, S w-L ∂μ := by
    rw [integral_sub hS (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [integral_deformedShiftSchurTraceResponse_eq_minorSquareTrace u hu i ht.le hz, ← mul_sub]
  change ‖(t : ℂ)*((∫ w, S w ∂μ)-L)‖ ≤ _
  rw [hI,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (integral_norm_normalizedMinorResolventSquareTraceComplex_sub_freeDeriv_le u i ht hz hK hG hLocal)) ht.le

end LevyProbe
