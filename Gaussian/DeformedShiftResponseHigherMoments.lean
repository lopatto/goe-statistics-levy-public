module

public import Gaussian.DeformedShiftDenominatorRowMoments
public import Gaussian.DeformedShiftResponseMean
import Gaussian.GOEConditioning
import Gaussian.ShiftExpectationBounds

/-! Arbitrary moments of the actual quadratic deletion response, with
its extra inverse height on the native central event. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators Matrix ENNReal

namespace LevyProbe

/-- The native Ward density controls the squared-cavity row at the same
measured event as the ordinary Schur row, at every positive integer order. -/
theorem integral_norm_pow_deformedShiftSchurTraceResponseCentered_le_of_native
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0)
    {k : ℕ} (hk : 0 < k) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hFree : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    (hLocal : ∀ w ∈ G, ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
      K/((n : ℝ)*|z.im|)) :
    let μ := gaussianFrom u t
    let a := |z.im|
    let Q (w : UpperEntries n) := deformedShiftSchurTraceResponseCentered w i t z.re z.im
    MemLp Q k μ ∧
      (∫ w, ‖Q w‖^k ∂μ) ≤
        2*Real.exp 1*(k.factorial : ℝ)*(200000*(t/(n : ℝ)))^k *
        ((Real.sqrt ((n : ℝ)*(M+K/((n : ℝ)*a))/a^3))^k+
          (Real.sqrt ((n : ℝ)/a^4))^k*μ.real Gᶜ) := by
  intro μ a Q
  let R (w : UpperEntries n) := minorResolvent w i z.re z.im
  let S (w : UpperEntries n) := R w*R w
  let J := {j : Fin n // j ≠ i}
  let U (w : UpperEntries n) := (Real.sqrt (squaredFrobenius (S w)))^k
  let L := Real.sqrt ((n : ℝ)*(M+K/((n : ℝ)*a))/a^3)
  let H := Real.sqrt ((n : ℝ)/a^4)
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have ha : 0 < a := abs_pos.mpr hz
  have hR (j l : J) : Measurable (fun w => R w j l) := measurable_minorResolvent_apply i j l z.re hz
  have hS (j l : J) : Measurable (fun w => S w j l) := by
    simp only [S,Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun p _ => (hR j p).mul (hR p l)
  have hU : Measurable U := by
    apply Measurable.pow_const
    apply Real.continuous_sqrt.measurable.comp
    exact Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun l _ => (hS j l).norm.pow_const 2
  have hU₀ (w : UpperEntries n) : 0 ≤ U w := by unfold U; positivity
  have hPt (w : UpperEntries n) : U w ≤
      (Real.sqrt ((n : ℝ)*|(normalizedMinorResolventTrace w i z.re z.im).im|/a^3))^k :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
      (squaredFrobenius_minorResolvent_square_le_abs_im_normalizedTrace w i z.re hz)) _
  have hL (w : UpperEntries n) (hw : w ∈ G) : U w ≤ L^k := by
    let m := normalizedMinorResolventTrace w i z.re z.im
    let F := deformedFreeStieltjesComplex u t z
    have hM' : |m.im| ≤ M+K/((n : ℝ)*a) := by
      calc
        |m.im| = |F.im+(m-F).im| := by rw [Complex.sub_im]; congr 1; ring
        _ ≤ |F.im|+|(m-F).im| := abs_add_le _ _
        _ ≤ _ := add_le_add hFree ((Complex.abs_im_le_norm _).trans (hLocal w hw))
    exact (hPt w).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM' (Nat.cast_nonneg _)) (by positivity))) _)
  have hH (w : UpperEntries n) : U w ≤ H^k := by
    have hM' := (Complex.abs_im_le_norm (normalizedMinorResolventTrace w i z.re z.im)).trans
      (norm_normalizedMinorResolventTrace_le_inv_abs_height w i z.re hz)
    refine (hPt w).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) _)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM' (Nat.cast_nonneg _))
      (by positivity)).trans_eq ?_
    change (n : ℝ)*a⁻¹/a^3 = (n : ℝ)/a^4
    ring
  have hUI : Integrable U μ := (integrable_const (H^k)).mono' hU.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (hU₀ w)]; exact hH w)
  have hCap := integral_le_of_nonneg_of_good_event (μ := μ) hU hU₀ hG (by unfold L; positivity) hL hH
  have hSI (w : UpperEntries n) : S (zeroSites w {i}) = S w := by
    simp only [S,R,minorResolvent_zeroSites_singleton]
  have hRaw : Integrable (fun w => (Real.sqrt (∑ j, ∑ l, ‖S (zeroSites w {i}) j l‖^2))^k) μ := by
    simpa only [hSI,U,squaredFrobenius] using hUI
  have hQ (w : UpperEntries n) : realRowQuadraticForm (S (zeroSites w {i})) (fun j => symmetricFill w i j)-
      ((t/(n : ℝ) : ℝ):ℂ)*(S (zeroSites w {i})).trace = Q w := by
    rw [hSI]
    have hq (j : J) : symmetricFill w i j = symmetricFill w j i := by simp [symmetricFill,min_comm,max_comm]
    simp only [hq,Q,S,R,deformedShiftSchurTraceResponseCentered,deformedShiftSchurTraceResponse_eq_realRowQuadraticForm_of_ne w i z.re hz]
  have hmQ : Measurable Q := by
    have he : Q = fun w => realRowQuadraticForm (S (zeroSites w {i})) (fun j => symmetricFill w i j)-
      ((t/(n : ℝ) : ℝ):ℂ)*(S (zeroSites w {i})).trace := (funext hQ).symm
    rw [he]
    exact measurable_centeredGaussianRowForm (fun w => S (zeroSites w {i})) (fun w j => symmetricFill w i j)
      (t/(n : ℝ)) (fun j l => (hS j l).comp (measurable_zeroSites {i}))
      (fun j => measurable_pi_apply (rowUpperIndex i j.val))
  have hQraw (w : UpperEntries n) : realRowQuadraticForm (S w) (fun j => symmetricFill w i j)-
      ((t/(n : ℝ) : ℝ):ℂ)*(S w).trace = Q w := by
    simpa only [hSI] using hQ w
  have h := integrable_norm_pow_gaussianMinorRowCentered_and_integral_le u hu i ht S hS hk hRaw
  dsimp only at h
  simp only [hSI,hQraw] at h
  refine ⟨(integrable_norm_rpow_iff (p := (k : ℝ≥0∞)) hmQ.aestronglyMeasurable
    (by simpa using hk.ne') (by simp)).1 ?_,?_⟩
  · simpa only [ENNReal.toReal_natCast,Real.rpow_natCast] using h.1
  · exact h.2.trans (mul_le_mul_of_nonneg_left hCap (by positivity))

/-- The actual Schur deletion response has every finite positive moment
on both half-planes. -/
theorem memLp_deformedShiftSchurTraceResponse_nat_of_ne
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0)
    {k : ℕ} (hk : 0 < k) :
    MemLp (fun w => deformedShiftSchurTraceResponse w i z.re z.im) k (gaussianFrom u t) := by
  let μ := gaussianFrom u t
  let a := |z.im|
  let Q (w : UpperEntries n) := deformedShiftSchurTraceResponseCentered w i t z.re z.im
  let v (w : UpperEntries n) := normalizedMinorResolventSquareTraceComplex w i z
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hFree : |(deformedFreeStieltjesComplex u t z).im| ≤ a⁻¹ :=
    (Complex.abs_im_le_norm _).trans (norm_deformedFreeStieltjesComplex_le_inv_abs_height
      (Nat.zero_lt_of_lt i.isLt) u ht hz)
  have hQ : MemLp Q k μ := (integral_norm_pow_deformedShiftSchurTraceResponseCentered_le_of_native
    u hu i ht hz hk (M := a⁻¹) (K := 0) (by positivity) le_rfl MeasurableSet.empty hFree
    (by simp)).1
  have hv : MemLp v k μ := (memLp_const ((a⁻¹)^2:ℝ)).of_le
    (measurable_normalizedMinorResolventSquareTraceComplex i hz).aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact
      norm_normalizedMinorResolventSquareTraceComplex_le w i hz)
  have hEq (w : UpperEntries n) : deformedShiftSchurTraceResponse w i z.re z.im = Q w+(t : ℂ)*v w := by
    simp only [Q,v,deformedShiftSchurTraceResponseCentered,normalizedMinorResolventSquareTraceComplex,
      Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  exact (memLp_congr_ae (ae_of_all _ hEq)).2 (hQ.add (hv.const_mul (t : ℂ)))

end LevyProbe
