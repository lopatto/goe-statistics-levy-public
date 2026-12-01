module

public import Gaussian.GOEFlow
import Gaussian.GOEStart
public import Gaussian.GOECharacteristicCovariance
public import Gaussian.DeformedShiftTraceReflection
import Gaussian.ShiftExpectationBounds

/-! On the narrow real-axis strip, the two contours use the same
characteristic weight. Their difference is an imaginary resolvent trace. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace LevyProbe

/-- Multiplying the positive trace's imaginary part by height gives a
nonnegative quantity increasing with the spectral height. -/
theorem height_mul_im_traceResolvent_le_of_height_le {n : ℕ}
    (w : UpperEntries n) (E : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a*(traceResolvent w E a).im ≤ b*(traceResolvent w E b).im := by
  have hb := ha.trans_le hab
  calc
    _ = b*((a/b)*(traceResolvent w E a).im) := by field_simp [hb.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (traceResolvent_im_height w E ha hab).1 hb.le

theorem im_traceResolvent_nonneg_of_pos_height {n : ℕ} (w : UpperEntries n) (E : ℝ)
    {a : ℝ} (ha : 0 < a) : 0 ≤ (traceResolvent w E a).im := by
  rw [traceResolvent_im_eq_sum]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

/-- If the upper-bound imaginary trace is controlled on a measurable
set, the normalized Poisson count at that height has a controlled mean. -/
theorem integral_im_traceResolvent_le_of_good_event {n : ℕ} (hn : 0 < n)
    {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    (E : ℝ) {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, (traceResolvent w E b).im ≤ M) :
    (∫ w, (traceResolvent w E b).im ∂μ) ≤ M+b⁻¹*μ.real Gᶜ := by
  have hm : Measurable (fun w : UpperEntries n => (traceResolvent w E b).im) :=
    Complex.continuous_im.measurable.comp ((continuous_traceResolvent E b hb.ne').measurable)
  exact integral_le_of_nonneg_of_good_event hm
    (fun w => im_traceResolvent_nonneg_of_pos_height w E hb) hG hM hLocal
    (fun w => (Complex.im_le_norm _).trans (norm_traceResolvent_le_inv_height hn w E b hb))

/-- Reflecting the spectral height with the *same* bounded tilt replaces
the difference by the imaginary trace. The nominal small height can
therefore be charged to a single upper Poisson count. -/
theorem norm_height_mul_shiftResolventCovariance_sub_reflect_le
    {n : ℕ} (hn : 0 < n) {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    {W : UpperEntries n → ℂ} (hW : Measurable W) (hWb : ∀ w, ‖W w‖ ≤ 1)
    (E : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖(a : ℂ)*(shiftResolventCovariance μ W E a-shiftResolventCovariance μ W E (-a))‖ ≤
      4*(n : ℝ)*b*(∫ w, (traceResolvent w E b).im ∂μ) := by
  let X (w : UpperEntries n) := traceResolvent w E a
  let Y (w : UpperEntries n) := traceResolvent w E (-a)
  let F (w : UpperEntries n) := (a : ℂ)*(X w-Y w)
  let T (w : UpperEntries n) := (traceResolvent w E b).im
  have hb := ha.trans_le hab
  have hXm : Measurable X := (continuous_traceResolvent E a ha.ne').measurable
  have hYm : Measurable Y := (continuous_traceResolvent E (-a) (neg_ne_zero.mpr ha.ne')).measurable
  have hXI : Integrable X μ := (integrable_const a⁻¹).mono' hXm.aestronglyMeasurable
    (ae_of_all _ fun w => norm_traceResolvent_le_inv_height hn w E a ha)
  have hYI : Integrable Y μ := (integrable_const a⁻¹).mono' hYm.aestronglyMeasurable
    (ae_of_all _ fun w => by simpa only [Y,traceResolvent_reflect_height,Complex.norm_conj] using
      norm_traceResolvent_le_inv_height hn w E a ha)
  have hF : Integrable F μ := (hXI.sub hYI).const_mul _
  have hWX : Integrable (fun w => W w*X w) μ := hXI.bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWb)
  have hWY : Integrable (fun w => W w*Y w) μ := hYI.bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWb)
  have hTI : Integrable T μ := (integrable_const b⁻¹).mono'
    (Complex.continuous_im.measurable.comp (continuous_traceResolvent E b hb.ne').measurable).aestronglyMeasurable
    (ae_of_all _ fun w => (Complex.abs_im_le_norm _).trans (norm_traceResolvent_le_inv_height hn w E b hb))
  have hEq (w : UpperEntries n) : X w-Y w = 2*(Complex.ofReal (X w).im)*Complex.I := by
    have hy : Y w = conj (X w) := traceResolvent_reflect_height w E a
    rw [hy]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  have hPoint (w : UpperEntries n) : ‖F w‖ ≤ 2*b*T w := by
    unfold F
    rw [hEq,norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Complex.norm_real,Complex.norm_ofNat,Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg (im_traceResolvent_nonneg_of_pos_height w E ha)]
    change a*(2*(traceResolvent w E a).im) ≤ 2*b*(traceResolvent w E b).im
    calc
      _ = 2*(a*(traceResolvent w E a).im) := by ring
      _ ≤ 2*(b*(traceResolvent w E b).im) := mul_le_mul_of_nonneg_left
        (height_mul_im_traceResolvent_le_of_height_le w E ha hab) (by norm_num)
      _ = _ := by ring
  have hMean : (∫ w, ‖F w‖ ∂μ) ≤ (2*b)*(∫ w, T w ∂μ) := by
    rw [← integral_const_mul]
    exact integral_mono hF.norm (hTI.const_mul _) hPoint
  have hCov : (a : ℂ)*(complexBilinearCovariance μ W X-complexBilinearCovariance μ W Y) =
      complexBilinearCovariance μ W F := by
    unfold complexBilinearCovariance F
    simp_rw [mul_left_comm (W _) (a : ℂ),integral_const_mul,mul_sub]
    rw [integral_sub hWX hWY,integral_sub hXI hYI]
    ring
  rw [shiftResolventCovariance_eq_nat_mul_complexBilinearCovariance hn μ W E a,
    shiftResolventCovariance_eq_nat_mul_complexBilinearCovariance hn μ W E (-a)]
  change ‖(a : ℂ)*((n : ℂ)*complexBilinearCovariance μ W X-
    (n : ℂ)*complexBilinearCovariance μ W Y)‖ ≤ _
  rw [show (a : ℂ)*((n : ℂ)*complexBilinearCovariance μ W X-(n : ℂ)*complexBilinearCovariance μ W Y) =
    (n : ℂ)*((a : ℂ)*(complexBilinearCovariance μ W X-complexBilinearCovariance μ W Y)) by ring,
    hCov,norm_mul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_complexBilinearCovariance_le hF hWb).trans
    (mul_le_mul_of_nonneg_left hMean zero_le_two)) (Nat.cast_nonneg _)).trans_eq ?_
  unfold T
  ring

end LevyProbe
