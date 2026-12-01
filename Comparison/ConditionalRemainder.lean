module

public import Comparison.ConditionalGaussianMoments
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! Integration of one-site bounds with polynomial Gaussian growth on the bad event. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Nat

namespace LevyProbe

private theorem one_add_abs_pow_le (x : ℝ) (m : ℕ) :
    (1+|x|)^m ≤ (2:ℝ)^m * (1+x^(2*m)) := by
  by_cases h : |x| ≤ 1
  · have hpow : (1+|x|)^m ≤ (2:ℝ)^m := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hEven : Even (2*m) := ⟨m, two_mul m⟩
    have hx : 0 ≤ x^(2*m) := by rw [← hEven.pow_abs]; positivity
    exact hpow.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  · have hpow : (1+|x|)^m ≤ (2*|x|)^m := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hEven : Even (2*m) := ⟨m, two_mul m⟩
    calc
      _ ≤ (2:ℝ)^m*|x|^m := by rw [mul_pow] at hpow; exact hpow
      _ ≤ (2:ℝ)^m*|x|^(2*m) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (le_of_lt (not_le.mp h)) (by omega)) (by positivity)
      _ ≤ _ := by
        rw [hEven.pow_abs]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- Every polynomial in one plus the absolute Gaussian entry is integrable
under the exact conditional label law. -/
theorem integrable_conditionalLabelLaw_one_add_abs_goe_pow {α : ℝ} (p : Cutoffs α)
    (law : EntryLaw α) {n : ℕ} (label : UpperIndex n → Bool) (k : UpperIndex n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) (m : ℕ) :
    Integrable (fun xw => (1+|xw.2 k|)^m) (conditionalLabelLaw p law label) := by
  let μ := conditionalLabelLaw p law label
  have _ : IsProbabilityMeasure μ := cond_isProbabilityMeasure hp.ne'
  have hW : Measurable (fun xw : UpperEntries n × UpperEntries n => xw.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  have hV := integrable_conditionalLabelLaw_goe_pow p law label k hp (2*m)
  have hDom : Integrable (fun xw : UpperEntries n × UpperEntries n =>
      (2:ℝ)^m * (1+(xw.2 k)^(2*m))) μ := by
    simpa only [Pi.add_apply] using ((integrable_const (1:ℝ)).add hV).const_mul ((2:ℝ)^m)
  have hM : Measurable (fun xw : UpperEntries n × UpperEntries n => (1+|xw.2 k|)^m) := by fun_prop
  refine hDom.mono' hM.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun xw => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1 + |xw.2 k|)^m)]
    exact one_add_abs_pow_le (xw.2 k) m

/-- A good-event majorant and a polynomial Gaussian bound on the remaining
event control the norm of a labeled expectation. -/
theorem norm_integral_conditionalLabelLaw_le_good_bad_gaussian {α : ℝ} (p : Cutoffs α)
    (law : EntryLaw α) {n : ℕ} (hn : 0 < n) (label : UpperIndex n → Bool) (k : UpperIndex n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) {m r : ℕ} (hmr : m ≤ 2*r)
    {bad : Set (UpperEntries n × UpperEntries n)} (hbad : MeasurableSet bad)
    {f good : UpperEntries n × UpperEntries n → ℝ} (hg : Integrable good (conditionalLabelLaw p law label))
    (hg₀ : ∀ xw, 0 ≤ good xw) (hgood : ∀ xw ∉ bad, ‖f xw‖ ≤ good xw)
    {L : ℝ} (hL : 0 ≤ L) (hbadF : ∀ xw ∈ bad, ‖f xw‖ ≤ L*(1+|xw.2 k|)^m) :
    ‖∫ xw, f xw ∂(conditionalLabelLaw p law label)‖ ≤
      (∫ xw, good xw ∂(conditionalLabelLaw p law label)) +
        L * 2^m * ((conditionalLabelLaw p law label).real bad + ((2*r-1)‼ : ℝ) * (2/(n:ℝ))^r) := by
  let μ := conditionalLabelLaw p law label
  let w (xw : UpperEntries n × UpperEntries n) := (1+|xw.2 k|)^m
  let h := bad.indicator (fun xw => L*w xw)
  have hi : Integrable h μ := ((integrable_conditionalLabelLaw_one_add_abs_goe_pow p law label k hp m).const_mul L).indicator hbad
  calc
    _ ≤ ∫ xw, good xw + h xw ∂μ := by
      apply norm_integral_le_of_norm_le (hg.add hi)
      exact Filter.Eventually.of_forall fun xw => by
        change ‖f xw‖ ≤ good xw + h xw
        by_cases hx : xw ∈ bad
        · simp only [h, indicator_of_mem hx]
          exact (hbadF xw hx).trans (le_add_of_nonneg_left (hg₀ xw))
        · simpa only [h, indicator_of_notMem hx, add_zero] using hgood xw hx
    _ = (∫ xw, good xw ∂μ) + L*(∫ xw in bad, w xw ∂μ) := by
      rw [integral_add hg hi, integral_indicator hbad, integral_const_mul]
    _ ≤ _ := by
      rw [mul_assoc L]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (setIntegral_conditionalLabelLaw_one_add_abs_goe_pow_le p law hn label k hp hmr hbad) hL) _

end LevyProbe
