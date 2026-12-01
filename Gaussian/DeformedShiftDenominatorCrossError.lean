module

public import Gaussian.DeformedShiftDenominatorCrossWick
public import Gaussian.ShiftDividedDifferenceValueBound
public import Gaussian.ShiftDividedDifferenceClippedRadius
public import Gaussian.DeformedShiftAnalyticKernel
public import Gaussian.ShiftCenteredSecondMoment
import Gaussian.GOEConditioning
import Gaussian.ShiftExpectationBounds
import TauCeti.Analysis.Matrix.L2OpNorm

/-! The actual two-height denominator contraction is replaced by the
native free divided difference, retaining the diagonal Wick term. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Matrix
open scoped Matrix.Norms.L2Operator

namespace LevyProbe

/-- The genuine centered denominator Wick product has its deterministic
free response with the measured native local-law error. -/
theorem norm_integral_centered_schurDenominators_sub_freeDividedDifference_le_of_radius
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z q : ℂ} (hz : z.im ≠ 0) (hq : q.im ≠ 0) (hne : z ≠ q)
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : ∀ w, ‖T w‖ ≤ C)
    {K R₀ : ℝ} (hK : 0 ≤ K) (hR : 0 < R₀) (hRb : R₀ ≤ |q.im|/2)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hP : (gaussianFrom u t).real Gᶜ ≤ 1/(n : ℝ)^2)
    (hLocal : ∀ w ∈ G, ∀ v ∈ insert z (Metric.closedBall q R₀),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    let μ := gaussianFrom u t
    let W (w : UpperEntries n) := T (zeroSites w {i})
    let A (v : ℂ) (w : UpperEntries n) := deformedShiftSchurDenominator w i v.re v.im
    let D := deformedShiftFreeDividedDifference u t z q
    ‖(n : ℂ)*(∫ w, W w*((A z w-(∫ y, A z y ∂μ))*(A q w-(∫ y, A q y ∂μ))) ∂μ) -
      (2*(t : ℂ)+2*(t : ℂ)^2*D)*(∫ w, W w ∂μ)‖ ≤
      2*t^2*C*(5*K/((n : ℝ)*|z.im| * R₀)+11/(|z.im| * |q.im|)*μ.real Gᶜ)+
        t^2*C*(K+2)^2/((n : ℝ)*|z.im| * |q.im|) := by
  intro μ W A D
  let N := (n : ℝ)
  let a := |z.im|
  let b := |q.im|
  let J := {j : Fin n // j ≠ i}
  let F := deformedFreeStieltjesComplex u t
  let m (v : ℂ) (w : UpperEntries n) := normalizedMinorResolventTrace w i v.re v.im
  let X (v : ℂ) (w : UpperEntries n) := m v w-(∫ y, m v y ∂μ)
  let R (v : ℂ) (w : UpperEntries n) := minorResolvent w i v.re v.im
  let Y (w : UpperEntries n) := (R z w*R q w).trace/(n : ℂ)
  let p := μ.real Gᶜ
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hn := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hNc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have ha : 0 < a := abs_pos.mpr hz
  have hb : 0 < b := abs_pos.mpr hq
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC u)
  have hWm : Measurable W := hT.comp (measurable_zeroSites {i})
  have hW (w : UpperEntries n) : ‖W w‖ ≤ C := hC (zeroSites w {i})
  have hWi : Integrable W μ := (integrable_const C).mono' hWm.aestronglyMeasurable (ae_of_all _ hW)
  have hCard : (Fintype.card J : ℝ) ≤ N := by
    change (Fintype.card J : ℝ) ≤ (n : ℝ)
    have hJ : Fintype.card J ≤ n := by
      simpa only [J,Fintype.card_fin] using (Fintype.card_subtype_le (fun j : Fin n => j ≠ i))
    exact_mod_cast hJ
  have hYm : Measurable Y := by
    simp only [Y,R,Matrix.trace,Matrix.diag,Matrix.mul_apply]
    exact (Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun k _ =>
      (measurable_minorResolvent_apply i j k z.re hz).mul
        (measurable_minorResolvent_apply i k j q.re hq)).div_const _
  have hY (w : UpperEntries n) : ‖Y w‖ ≤ 1/(a*b) := by
    have hR : ‖R z w*R q w‖ ≤ a⁻¹*b⁻¹ := (norm_mul_le _ _).trans
      (mul_le_mul (opNorm_minorResolvent_le_inv_abs_height w i z.re hz)
        (opNorm_minorResolvent_le_inv_abs_height w i q.re hq) (norm_nonneg _) (by positivity))
    unfold Y
    rw [norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ hN).2
    refine ((Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
      (mul_le_mul hCard hR (norm_nonneg _) hN.le)).trans_eq ?_
    field_simp [ha.ne',hb.ne']
  have hDId : D = (F z-F q)/(z-q) := deformedShiftFreeDividedDifference_of_ne u t hne
  have hD : ‖D‖ ≤ 10/(a*b) := by
    rw [hDId]
    have h := norm_shiftDividedDifference_le_of_local_height_bound hz hq hne
      (fun v hv => differentiableAt_deformedFreeStieltjesComplex hn u ht hv) zero_le_one
      (by simpa only [one_div] using norm_deformedFreeStieltjesComplex_le_inv_abs_height hn u ht.le hz)
      (fun v hv => by
        have hv₀ := abs_pos.mp ((half_pos hb).trans_le (half_abs_im_le_of_mem_closedBall hv))
        simpa only [one_div] using norm_deformedFreeStieltjesComplex_le_inv_abs_height hn u ht.le hv₀)
    simpa only [mul_one] using h
  have hGood (w : UpperEntries n) (hw : w ∈ G) : ‖Y w-D‖ ≤ 5*K/(N*a*R₀) := by
    let f (v : ℂ) := m v w-F v
    have hd (v : ℂ) (hv : v.im ≠ 0) : DifferentiableAt ℂ f v :=
      (hasDerivAt_normalizedMinorResolventTrace_complex w i hv).differentiableAt.sub
        (differentiableAt_deformedFreeStieltjesComplex hn u ht hv)
    have hYEq : Y w = (m z w-m q w)/(z-q) :=
      normalizedMinorResolvent_productTrace_eq_dividedDifference w i hz hq hne
    rw [hYEq,hDId,← sub_div]
    have he : m z w-m q w-(F z-F q) = f z-f q := by unfold f; ring
    rw [he]
    refine ((norm_value_deriv_shiftDividedDifference_le_of_clipped_radius hz hne hd hR hRb (div_nonneg hK hN.le)
      (by rw [div_div]; exact hLocal w hw z (mem_insert _ _))
      (fun v hv => by rw [div_div]; exact hLocal w hw v (mem_insert_of_mem _ hv))).1).trans_eq ?_
    change 5*(K/N)/(a*R₀) = 5*K/(N*a*R₀)
    field_simp [hN.ne',ha.ne',hR.ne'] <;> ring
  have hBad (w : UpperEntries n) : ‖Y w-D‖ ≤ 11/(a*b) :=
    ((norm_sub_le _ _).trans (add_le_add (hY w) hD)).trans_eq (by ring)
  have hYi : Integrable Y μ := (integrable_const (1/(a*b))).mono' hYm.aestronglyMeasurable (ae_of_all _ hY)
  have hV := integral_le_of_nonneg_of_good_event (μ := μ) (hYm.sub_const D).norm
    (fun w => norm_nonneg (Y w-D)) hG (by positivity) hGood hBad
  have hWY : ‖∫ w, W w*(Y w-D) ∂μ‖ ≤ C*(5*K/(N*a*R₀)+11/(a*b)*p) := by
    refine (norm_integral_le_of_norm_le ((hYi.sub (integrable_const D)).norm.const_mul C)
      (ae_of_all _ fun w => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hW w) (norm_nonneg _))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hV hC₀
  have hX (v : ℂ) (hv : v.im ≠ 0) : MemLp (X v) 2 μ := by
    have hm : MemLp (m v) 2 μ := (memLp_const (|v.im|⁻¹ : ℝ)).of_le
      (measurable_normalizedMinorResolventTrace i v.re hv).aestronglyMeasurable (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact norm_normalizedMinorResolventTrace_le_inv_abs_height w i v.re hv)
    exact hm.sub (memLp_const _)
  have hSqrt (v : ℂ) (hv : v.im ≠ 0) (hV : v ∈ insert z (Metric.closedBall q R₀)) :
      Real.sqrt (∫ w, ‖X v w‖^2 ∂μ) ≤ (K+2)/(N*|v.im|) := by
    have hCap (w : UpperEntries n) : ‖m v w-F v‖ ≤ 2/|v.im| :=
      ((norm_sub_le _ _).trans (add_le_add (norm_normalizedMinorResolventTrace_le_inv_abs_height w i v.re hv)
        (norm_deformedFreeStieltjesComplex_le_inv_abs_height hn u ht.le hv))).trans_eq (by ring)
    have h := integral_norm_sq_sub_mean_le_of_good_event (μ := μ)
      (measurable_normalizedMinorResolventTrace i v.re hv) (F v) hG (by positivity)
      (fun w hw => hLocal w hw v hV) hCap
    refine (Real.sqrt_le_sqrt h).trans ?_
    have h' := add_le_add (le_refl ((K/(N*|v.im|))^2)) (mul_le_mul_of_nonneg_left hP (sq_nonneg (2/|v.im|)))
    refine (Real.sqrt_le_sqrt h').trans ?_
    refine (Real.sqrt_le_sqrt (show _ ≤ ((K+2)/(N*|v.im|))^2 by
      field_simp [hN.ne',(abs_pos.mpr hv).ne']
      nlinarith only [hK])).trans_eq (Real.sqrt_sq (by positivity))
  have hVar := (norm_integral_tilted_mul_le_sqrt_moments (hX z hz) (hX q hq) hC₀ hW).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hSqrt z hz (mem_insert _ _)) hC₀)
      (hSqrt q hq (mem_insert_of_mem _ (Metric.mem_closedBall_self hR.le)))
      (Real.sqrt_nonneg _) (by positivity))
  have hWick := integral_mul_centered_deformedShiftSchurDenominator_cross_eq u hu i ht.le hz hq T hT hC
  have hTrace (w : UpperEntries n) : (R z w*R q w).trace = (n : ℂ)*Y w := by unfold Y; field_simp [hNc]
  dsimp only at hWick
  change (∫ w, W w*((A z w-(∫ y, A z y ∂μ))*(A q w-(∫ y, A q y ∂μ))) ∂μ) =
    (t : ℂ)^2*(∫ w, W w*(X z w*X q w) ∂μ)+((2*t/(n : ℝ) : ℝ) : ℂ)*(∫ w, W w ∂μ)+
      2*((t/(n : ℝ) : ℝ) : ℂ)^2*(∫ w, W w*(R z w*R q w).trace ∂μ) at hWick
  simp_rw [hTrace,mul_left_comm (W _) (n : ℂ),integral_const_mul,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_mul,Complex.ofReal_ofNat] at hWick
  have hSub : (∫ w, W w*(Y w-D) ∂μ) = (∫ w, W w*Y w ∂μ)-D*(∫ w, W w ∂μ) := by
    simp only [mul_sub]
    rw [integral_sub (hYi.bdd_mul hWm.aestronglyMeasurable (ae_of_all _ hW)) (hWi.mul_const _),
      integral_mul_const,mul_comm D]
  rw [hWick]
  calc
    _ = ‖2*(t : ℂ)^2*(∫ w, W w*(Y w-D) ∂μ)+
        (n : ℂ)*(t : ℂ)^2*(∫ w, W w*(X z w*X q w) ∂μ)‖ := by
      congr 1
      rw [hSub]
      field_simp [hNc]
      ring
    _ ≤ _ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul,norm_mul,Complex.norm_ofNat,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.le]
        exact (mul_le_mul_of_nonneg_left hWY (by positivity)).trans_eq (by ring)
      · rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.le]
        refine (mul_le_mul_of_nonneg_left hVar (by positivity)).trans_eq ?_
        field_simp [(ne_of_gt (show 0 < (n : ℝ) from hN)),ha.ne',hb.ne'] <;> ring

/-- The half-height cross error retains its original constants. -/
theorem norm_integral_centered_schurDenominators_sub_freeDividedDifference_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z q : ℂ} (hz : z.im ≠ 0) (hq : q.im ≠ 0) (hne : z ≠ q)
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : ∀ w, ‖T w‖ ≤ C)
    {K : ℝ} (hK : 0 ≤ K) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hP : (gaussianFrom u t).real Gᶜ ≤ 1/(n : ℝ)^2)
    (hLocal : ∀ w ∈ G, ∀ v ∈ insert z (Metric.closedBall q (|q.im|/2)),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    let μ := gaussianFrom u t
    let W (w : UpperEntries n) := T (zeroSites w {i})
    let A (v : ℂ) (w : UpperEntries n) := deformedShiftSchurDenominator w i v.re v.im
    let D := deformedShiftFreeDividedDifference u t z q
    ‖(n : ℂ)*(∫ w, W w*((A z w-(∫ y, A z y ∂μ))*(A q w-(∫ y, A q y ∂μ))) ∂μ) -
      (2*(t : ℂ)+2*(t : ℂ)^2*D)*(∫ w, W w ∂μ)‖ ≤
      2*t^2*C*(10*K/((n : ℝ)*|z.im| * |q.im|)+11/(|z.im| * |q.im|)*μ.real Gᶜ)+
        t^2*C*(K+2)^2/((n : ℝ)*|z.im| * |q.im|) := by
  have hb := abs_pos.mpr hq
  have h := norm_integral_centered_schurDenominators_sub_freeDividedDifference_le_of_radius
    u hu i ht hz hq hne T hT hC hK (half_pos hb) (show |q.im|/2 ≤ |q.im|/2 from le_rfl)
    hG hP hLocal
  refine h.trans_eq ?_
  field_simp [hb.ne', (abs_pos.mpr hz).ne', (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt) : (0:ℝ) < n).ne'] <;> ring

end LevyProbe
