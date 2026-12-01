module

public import Gaussian.DeformedShiftCrossDerivativeError
public import Gaussian.DeformedShiftSchurCrossDerivative
import Gaussian.ShiftExpectationBounds
import TauCeti.Analysis.Matrix.L2OpNorm

/-! Averaging the exact two-height Wick response under the native minor law. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace LevyProbe

/-- The conditional off-diagonal A/B contraction can be replaced by the
actual free divided-difference derivative under any bounded cavity tilt.
The complement of the good event is controlled by the global height bounds. -/
theorem norm_integral_schurCrossResponse_sub_freeDividedDerivative_le_of_trace_error
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) (hne : z ≠ z')
    (T : UpperEntries n → ℂ) (hT : Measurable T) {M : ℝ} (hM : ∀ w, ‖T w‖ ≤ M)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G) {E : ℝ} (hE : 0 ≤ E)
    (hTrace : ∀ w ∈ G,
      ‖(minorResolvent w i z.re z.im*(minorResolvent w i z'.re z'.im*
        minorResolvent w i z'.re z'.im)).trace/(n : ℂ)-
        deriv (fun v => (deformedFreeStieltjesComplex u t z-deformedFreeStieltjesComplex u t v)/(z-v)) z'‖ ≤ E) :
    let μ := gaussianFrom u t
    let W (w : UpperEntries n) := T (zeroSites w {i})
    let Q₁ (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ z.re z.im
    let Q₂ (w : UpperEntries n) := deformedShiftSchurTraceResponseCentered w i t z'.re z'.im
    let F := deformedFreeStieltjesComplex u t
    let L := deriv (fun v => (F z-F v)/(z-v)) z'
    ‖(n : ℂ)*(∫ w, W w*(Q₁ w*Q₂ w) ∂μ)-2*(t : ℂ)^2*L*(∫ w, W w ∂μ)‖ ≤
      2*t^2*M*(E+81/(|z.im| * |z'.im|^2)*μ.real Gᶜ) := by
  intro μ W Q₁ Q₂ F L
  let J := {j : Fin n // j ≠ i}
  let A (w : UpperEntries n) := minorResolvent w i z.re z.im
  let B (w : UpperEntries n) := minorResolvent w i z'.re z'.im
  let X (w : UpperEntries n) := (A w*(B w*B w)).trace/(n : ℂ)
  let Y (w : UpperEntries n) := X w-L
  let a := |z.im|
  let b := |z'.im|
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have hn := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha : 0 < a := abs_pos.mpr hz
  have hb : 0 < b := abs_pos.mpr hz'
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM u)
  have hCard : (Fintype.card J : ℝ) ≤ n := by
    exact_mod_cast (show Fintype.card J ≤ n by
      simpa only [J,Fintype.card_fin] using Fintype.card_subtype_le (fun j : Fin n => j ≠ i))
  have hX (w : UpperEntries n) : ‖X w‖ ≤ 1/(a*b^2) := by
    have hA := opNorm_minorResolvent_le_inv_abs_height w i z.re hz
    have hB := opNorm_minorResolvent_le_inv_abs_height w i z'.re hz'
    have hProd : ‖A w*(B w*B w)‖ ≤ a⁻¹*b⁻¹^2 := by
      refine (norm_mul_le _ _).trans (mul_le_mul hA ?_ (norm_nonneg _) (by positivity))
      rw [pow_two]
      exact (norm_mul_le _ _).trans (mul_le_mul hB hB (norm_nonneg _) (by positivity))
    change ‖(A w*(B w*B w)).trace/(n : ℂ)‖ ≤ _
    rw [norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ hN).2
    calc
      _ ≤ (Fintype.card J : ℝ)*‖A w*(B w*B w)‖ := Matrix.norm_trace_le_card_mul_l2_opNorm _
      _ ≤ (n : ℝ)*(a⁻¹*b⁻¹^2) := mul_le_mul hCard hProd (norm_nonneg _) hN.le
      _ = _ := by field_simp [ha.ne',hb.ne']
  have hL : ‖L‖ ≤ 80/(a*b^2) := by
    have h := norm_deriv_dividedDifference_le_of_local_height_bound hz hz' hne
      (fun v hv => differentiableAt_deformedFreeStieltjesComplex hn u ht hv) zero_le_one
      (by simpa only [one_div] using (norm_deformedFreeStieltjesComplex_le_inv_abs_height hn u ht.le hz))
      (fun v hv => by
        have hp := half_abs_im_le_of_mem_closedBall hv
        exact (by simpa only [one_div] using
          norm_deformedFreeStieltjesComplex_le_inv_abs_height hn u ht.le (abs_pos.mp ((half_pos hb).trans_le hp))))
    simpa only [mul_one] using h
  have hYBad (w : UpperEntries n) : ‖Y w‖ ≤ 81/(a*b^2) := by
    refine (norm_sub_le _ _).trans ((add_le_add (hX w) hL).trans_eq ?_)
    rw [← add_div]
    norm_num
  have hYGood (w : UpperEntries n) (hw : w ∈ G) : ‖Y w‖ ≤ E := hTrace w hw
  have hXm : Measurable X := by
    simp only [X,A,B,Matrix.trace,Matrix.diag,Matrix.mul_apply]
    exact (Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun k _ =>
      (measurable_minorResolvent_apply i j k z.re hz).mul
        (Finset.measurable_fun_sum _ fun l _ =>
          (measurable_minorResolvent_apply i k l z'.re hz').mul
            (measurable_minorResolvent_apply i l j z'.re hz'))).div_const _
  have hW : Measurable W := hT.comp (measurable_zeroSites {i})
  have hWb (w : UpperEntries n) : ‖W w‖ ≤ M := hM _
  have hWI : Integrable W μ := (integrable_const M).mono' hW.aestronglyMeasurable (ae_of_all _ hWb)
  have hXI : Integrable X μ := (integrable_const (1/(a*b^2))).mono' hXm.aestronglyMeasurable (ae_of_all _ hX)
  have hYI : Integrable Y μ := hXI.sub (integrable_const _)
  have hBound := integral_le_of_nonneg_of_good_event (μ := μ) (hXm.sub_const L).norm (fun w => norm_nonneg (Y w))
    hG hE hYGood hYBad
  have hWeighted : ‖∫ w, W w*Y w ∂μ‖ ≤ M*(E+81/(a*b^2)*μ.real Gᶜ) := by
    refine (norm_integral_le_of_norm_le (hYI.norm.const_mul M) (ae_of_all _ fun w => ?_)).trans ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hWb w) (norm_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hBound hM₀
  have hWick := integral_mul_schurFluctuation_traceResponse_eq_dividedDifference_deriv_of_ne u hu i ht.le
    hz hz' hne T hT hM
  have hCross (w : UpperEntries n) : deriv (fun v =>
      (normalizedMinorResolventTrace w i z.re z.im-normalizedMinorResolventTrace w i v.re v.im)/(z-v)) z' = X w :=
    (hasDerivAt_minorResolvent_dividedDifference w i hz hz' hne).deriv
  dsimp only at hWick
  simp_rw [hCross] at hWick
  change ‖(n : ℂ)*(∫ w, W w*(Q₁ w*Q₂ w) ∂μ)-2*(t : ℂ)^2*L*(∫ w, W w ∂μ)‖ ≤ _
  rw [hWick]
  have hY : (∫ w, W w*Y w ∂μ) = (∫ w, W w*X w ∂μ)-L*(∫ w, W w ∂μ) := by
    simp only [Y,mul_sub]
    rw [integral_sub (hXI.bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWb)) (hWI.mul_const _),
      integral_mul_const,mul_comm L]
  change ‖2*(t : ℂ)^2*(∫ w, W w*X w ∂μ) -
    2*(t : ℂ)^2*L*(∫ w, W w ∂μ)‖ ≤ _
  have he : 2*(t : ℂ)^2*(∫ w, W w*X w ∂μ) -
      2*(t : ℂ)^2*L*(∫ w, W w ∂μ) = (2*(t : ℂ)^2)*(∫ w, W w*Y w ∂μ) := by
    rw [hY]
    ring
  rw [he,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.le]
  norm_num only [Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left hWeighted (by positivity)).trans_eq (by ring)

/-- The original half-height estimate applies the same exact
conditional expectation to its native square-trace bound. -/
theorem norm_integral_schurCrossResponse_sub_freeDividedDerivative_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) (hne : z ≠ z')
    (T : UpperEntries n → ℂ) (hT : Measurable T) {M : ℝ} (hM : ∀ w, ‖T w‖ ≤ M)
    {K : ℝ} (hK : 0 ≤ K) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ∀ v ∈ insert z (Metric.closedBall z' (|z'.im|/2)),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    let μ := gaussianFrom u t
    let W (w : UpperEntries n) := T (zeroSites w {i})
    let Q₁ (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ z.re z.im
    let Q₂ (w : UpperEntries n) := deformedShiftSchurTraceResponseCentered w i t z'.re z'.im
    let F := deformedFreeStieltjesComplex u t
    let L := deriv (fun v => (F z-F v)/(z-v)) z'
    ‖(n : ℂ)*(∫ w, W w*(Q₁ w*Q₂ w) ∂μ)-2*(t : ℂ)^2*L*(∫ w, W w ∂μ)‖ ≤
      2*t^2*M*(80*K/((n : ℝ)*|z.im| * |z'.im|^2)+81/(|z.im| * |z'.im|^2)*μ.real Gᶜ) := by
  exact norm_integral_schurCrossResponse_sub_freeDividedDerivative_le_of_trace_error
    u hu i ht hz hz' hne T hT hM hG (by positivity) (fun w hw =>
      norm_normalizedMinorCrossSquareTrace_sub_freeDividedDerivative_le u w i ht hz hz' hne hK
        (hLocal w hw z (Set.mem_insert _ _))
        (fun v hv => hLocal w hw v (Set.mem_insert_of_mem _ hv)))

/-- The actual off-diagonal Wick response also holds with the measured
square trace on the clipped native Cauchy disk. -/
theorem norm_integral_schurCrossResponse_sub_freeDividedDerivative_le_of_radius
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) (hne : z ≠ z')
    (T : UpperEntries n → ℂ) (hT : Measurable T) {M : ℝ} (hM : ∀ w, ‖T w‖ ≤ M)
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 < R) (hRb : R ≤ |z'.im|/2)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ∀ v ∈ insert z (Metric.closedBall z' R),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    let μ := gaussianFrom u t
    let W (w : UpperEntries n) := T (zeroSites w {i})
    let Q₁ (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ z.re z.im
    let Q₂ (w : UpperEntries n) := deformedShiftSchurTraceResponseCentered w i t z'.re z'.im
    let F := deformedFreeStieltjesComplex u t
    let L := deriv (fun v => (F z-F v)/(z-v)) z'
    ‖(n : ℂ)*(∫ w, W w*(Q₁ w*Q₂ w) ∂μ)-2*(t : ℂ)^2*L*(∫ w, W w ∂μ)‖ ≤
      2*t^2*M*(32*K/((n : ℝ)*|z.im| *R^2)+81/(|z.im| * |z'.im|^2)*μ.real Gᶜ) := by
  exact norm_integral_schurCrossResponse_sub_freeDividedDerivative_le_of_trace_error
    u hu i ht hz hz' hne T hT hM hG (by positivity) (fun w hw =>
      norm_normalizedMinorCrossSquareTrace_sub_freeDividedDerivative_le_of_radius u w i ht hz hz' hne hK hR hRb
        (hLocal w hw z (Set.mem_insert _ _))
        (fun v hv => hLocal w hw v (Set.mem_insert_of_mem _ hv)))

end LevyProbe
