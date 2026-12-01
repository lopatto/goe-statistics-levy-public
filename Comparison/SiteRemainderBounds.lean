module

public import Comparison.ConditionalRemainder
public import Comparison.SiteMoments
import Comparison.SiteVelocityBounds
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! Weighted conditional expectations for the two site remainders and covariance term. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Nat

namespace LevyProbe

/-- A bounded coefficient at either site start may be multiplied by a
polynomially bounded nonnegative weight in the Gaussian moment estimate. -/
theorem norm_integral_siteCoefficient_le_good_bad {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (hn : 0 < n) (label : UpperIndex n → Bool) (k : UpperIndex n)
    (hp : 0 < jointWithGOE law n (labelClass p label))
    {X : UpperEntries n × UpperEntries n → UpperEntries n} (hX : Measurable X)
    {B : UpperEntries n → ℝ} (hB : Measurable B) (hB₀ : ∀ a, 0 ≤ B a)
    {C : ℝ} (hC : ∀ a, B a ≤ C) {m q r : ℕ} (hqr : q ≤ 2*r)
    {w : UpperEntries n × UpperEntries n → ℝ} (hw : Measurable w)
    (hw₀ : ∀ xw, 0 ≤ w xw) (hwUp : ∀ xw, w xw ≤ (1+|xw.2 k|)^m)
    {bad : Set (UpperEntries n × UpperEntries n)} (hbad : MeasurableSet bad)
    {f : UpperEntries n × UpperEntries n → ℝ} {S L : ℝ} (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hgood : ∀ xw ∉ bad, ‖f xw‖ ≤ S*(B (X xw)*w xw))
    (hbadF : ∀ xw ∈ bad, ‖f xw‖ ≤ L*(1+|xw.2 k|)^q) :
    ‖∫ xw, f xw ∂(conditionalLabelLaw p law label)‖ ≤
      S*(∫ xw, B (X xw)*w xw ∂(conditionalLabelLaw p law label)) +
        L*2^q*((conditionalLabelLaw p law label).real bad + ((2*r-1)‼ : ℝ)*(2/(n:ℝ))^r) := by
  let μ := conditionalLabelLaw p law label
  let g (xw : UpperEntries n × UpperEntries n) := B (X xw)*w xw
  have hg : Measurable g := (hB.comp hX).mul hw
  have hC₀ (xw : UpperEntries n × UpperEntries n) : 0 ≤ C := (hB₀ (X xw)).trans (hC _)
  have hg₀ (xw : UpperEntries n × UpperEntries n) : 0 ≤ g xw := mul_nonneg (hB₀ _) (hw₀ _)
  have hgInt : Integrable g μ :=
    ((integrable_conditionalLabelLaw_one_add_abs_goe_pow p law label k hp m).const_mul C).mono'
      hg.aestronglyMeasurable (Filter.Eventually.of_forall fun xw => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg₀ xw)]
        exact mul_le_mul (hC _) (hwUp _) (hw₀ _) (hC₀ xw))
  have h := norm_integral_conditionalLabelLaw_le_good_bad_gaussian p law hn label k hp hqr hbad
    (hgInt.const_mul S) (fun xw => mul_nonneg hS (hg₀ xw)) hgood hL hbadF
  rw [integral_const_mul] at h
  exact h

/-- The fourth-order remainder factors through a removed-start coefficient and
has the small fourth plus scaled Gaussian fourth moment size. -/
theorem norm_integral_removed_fourth_le_good_bad {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (hn : 0 < n) (label : UpperIndex n → Bool) (k : UpperIndex n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    (ht : gaussianTime p law n ≤ 1)
    {B : UpperEntries n → ℝ} (hB : Measurable B) (hB₀ : ∀ a, 0 ≤ B a)
    {C : ℝ} (hC : ∀ a, B a ≤ C) {q r : ℕ} (hqr : q ≤ 2*r)
    {bad : Set (UpperEntries n × UpperEntries n)} (hbad : MeasurableSet bad)
    {f : UpperEntries n × UpperEntries n → ℝ} {S L c : ℝ} (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hc : 0 ≤ c) (hmoment : (∫ t : ℝ, t^4 ∂cond (scaledEntryLaw law n) (belowCutoff ((n:ℝ)^(-p.ν)))) ≤ c) :
    let A (xw : UpperEntries n × UpperEntries n) := smallPart ((n:ℝ)^(-p.ν)) (xw.1 k)
    let Y (xw : UpperEntries n × UpperEntries n) := Real.sqrt (gaussianTime p law n)*xw.2 k
    let D (xw : UpperEntries n × UpperEntries n) := removedSiteStart p law γ xw k
    let μ := conditionalLabelLaw p law label
    (∀ xw ∉ bad, ‖f xw‖ ≤ S*(B (D xw)*(|A xw|+|Y xw|)^4)) →
    (∀ xw ∈ bad, ‖f xw‖ ≤ L*(1+|xw.2 k|)^q) →
    ‖∫ xw, f xw ∂μ‖ ≤
      S*(8*(c+12*(gaussianTime p law n/n)^2)*(∫ xw, B (D xw) ∂μ)) +
        L*2^q*(μ.real bad + ((2*r-1)‼ : ℝ)*(2/(n:ℝ))^r) := by
  intro A Y D μ hGood hBad
  let w (xw : UpperEntries n × UpperEntries n) := (|A xw|+|Y xw|)^4
  have hA : Measurable A := by
    have hsmall : Measurable (smallPart ((n:ℝ)^(-p.ν))) :=
      Measurable.ite (measurableSet_belowCutoff _) measurable_id measurable_const
    exact hsmall.comp ((measurable_pi_apply k).comp measurable_fst)
  have hY : Measurable Y := measurable_const.mul ((measurable_pi_apply k).comp measurable_snd)
  have hw : Measurable w := by dsimp only [w]; fun_prop
  have hw₀ (xw : UpperEntries n × UpperEntries n) : 0 ≤ w xw := by dsimp only [w]; positivity
  have hwUp (xw : UpperEntries n × UpperEntries n) : w xw ≤ (1+|xw.2 k|)^4 :=
    pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) (comparisonSite_amplitude_bounds p law hn hγ xw k ht).2.2.1 _
  have h := norm_integral_siteCoefficient_le_good_bad p law hn label k hp
    (measurable_removed_site_start p law γ k) hB hB₀ hC hqr hw hw₀ hwUp hbad hS hL hGood hBad
  have hFourth := integral_conditionalLabelLaw_removed_mul_fourth_amplitude_le p law label γ k hn hp
    hB hB₀ hC hc hmoment
  have hσ := mul_le_mul_of_nonneg_left (goeCoordinateVariance_le_two_div k) (gaussianTime_nonneg p law n)
  have hσ₀ : 0 ≤ gaussianTime p law n*(goeCoordinateVariance k : ℝ) :=
    mul_nonneg (gaussianTime_nonneg p law n) (NNReal.coe_nonneg _)
  have hσ' : gaussianTime p law n*(goeCoordinateVariance k : ℝ) ≤ 2*(gaussianTime p law n/n) :=
    hσ.trans_eq (by ring)
  have hσ₂ := pow_le_pow_left₀ hσ₀ hσ' 2
  have hm : 0 ≤ ∫ xw, B (D xw) ∂μ := integral_nonneg fun _ => hB₀ _
  refine h.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hFourth.trans ?_) hS) _)
  refine mul_le_mul_of_nonneg_right ?_ hm
  nlinarith only [hσ₂]

/-- The covariance replacement remainder factors into a large-start
coefficient, the middle second moment, and the Gaussian variance. -/
theorem norm_integral_large_middle_noise_le_good_bad {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (hn : 0 < n) (label : UpperIndex n → Bool) (k : UpperIndex n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    (ht : gaussianTime p law n ≤ 1)
    {B : UpperEntries n → ℝ} (hB : Measurable B) (hB₀ : ∀ a, 0 ≤ B a)
    {C : ℝ} (hC : ∀ a, B a ≤ C) {q r : ℕ} (hqr : q ≤ 2*r)
    {bad : Set (UpperEntries n × UpperEntries n)} (hbad : MeasurableSet bad)
    {f : UpperEntries n × UpperEntries n → ℝ} {S L c : ℝ} (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hc : 0 ≤ c) (hmoment : (∫ xw, (siteLambda p xw.1 k)^2 ∂(conditionalLabelLaw p law label)) ≤ c) :
    let Y (xw : UpperEntries n × UpperEntries n) := Real.sqrt (gaussianTime p law n)*xw.2 k
    let Λ (xw : UpperEntries n × UpperEntries n) := siteLambda p xw.1 k
    let U (xw : UpperEntries n × UpperEntries n) := largeSiteStart p law γ xw k
    let μ := conditionalLabelLaw p law label
    (∀ xw ∉ bad, ‖f xw‖ ≤ S*(B (U xw)*((Λ xw)^2*(Y xw)^2))) →
    (∀ xw ∈ bad, ‖f xw‖ ≤ L*(1+|xw.2 k|)^q) →
    ‖∫ xw, f xw ∂μ‖ ≤
      S*(2*(gaussianTime p law n/n)*c*(∫ xw, B (U xw) ∂μ)) +
        L*2^q*(μ.real bad + ((2*r-1)‼ : ℝ)*(2/(n:ℝ))^r) := by
  intro Y Λ U μ hGood hBad
  let w (xw : UpperEntries n × UpperEntries n) := (Λ xw)^2*(Y xw)^2
  have hΛ : Measurable Λ := measurable_siteLambda p k hn
  have hY : Measurable Y := measurable_const.mul ((measurable_pi_apply k).comp measurable_snd)
  have hw : Measurable w := (hΛ.pow_const 2).mul (hY.pow_const 2)
  have hw₀ (xw : UpperEntries n × UpperEntries n) : 0 ≤ w xw := by dsimp only [w]; positivity
  have hwUp (xw : UpperEntries n × UpperEntries n) : w xw ≤ (1+|xw.2 k|)^2 := by
    have ⟨_,_,hAmp,hMid⟩ := comparisonSite_amplitude_bounds p law hn hγ xw k ht
    have hNoise : |Y xw| ≤ 1+|xw.2 k| := (le_add_of_nonneg_left (abs_nonneg _)).trans hAmp
    have hY₂ := pow_le_pow_left₀ (abs_nonneg _) hNoise 2
    have hΛ₂ : (Λ xw)^2 ≤ 1 := by
      rw [← sq_abs]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hMid 2
    rw [sq_abs] at hY₂
    exact (mul_le_of_le_one_left (sq_nonneg _) hΛ₂).trans hY₂
  have h := norm_integral_siteCoefficient_le_good_bad p law hn label k hp
    (measurable_large_site_start p law γ k) hB hB₀ hC hqr hw hw₀ hwUp hbad hS hL hGood hBad
  have hMoment := integral_conditionalLabelLaw_large_mul_middle_sq_noise_sq p law label γ k hn hp hB
  have hσ := mul_le_mul_of_nonneg_left (goeCoordinateVariance_le_two_div k) (gaussianTime_nonneg p law n)
  have hσ' : gaussianTime p law n*(goeCoordinateVariance k : ℝ) ≤ 2*(gaussianTime p law n/n) := hσ.trans_eq (by ring)
  have hσ₀ : 0 ≤ gaussianTime p law n*(goeCoordinateVariance k : ℝ) :=
    mul_nonneg (gaussianTime_nonneg p law n) (NNReal.coe_nonneg _)
  have hm : 0 ≤ ∫ xw, B (U xw) ∂μ := integral_nonneg fun _ => hB₀ _
  refine h.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ hS) _)
  simp_rw [w, ← mul_assoc]
  rw [hMoment]
  calc
    _ ≤ ((∫ xw, B (U xw) ∂μ)*c)*(2*(gaussianTime p law n/n)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmoment hm) hσ' hσ₀ (mul_nonneg hm hc)
    _ = _ := by ring

/-- A large-start coefficient without a site weight obeys the same conditional
bad-event estimate as the two remainders. -/
theorem norm_integral_large_le_good_bad {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (hn : 0 < n) (label : UpperIndex n → Bool) (k : UpperIndex n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) (γ : ℝ)
    {B : UpperEntries n → ℝ} (hB : Measurable B) (hB₀ : ∀ a, 0 ≤ B a)
    {C : ℝ} (hC : ∀ a, B a ≤ C) {q r : ℕ} (hqr : q ≤ 2*r)
    {bad : Set (UpperEntries n × UpperEntries n)} (hbad : MeasurableSet bad)
    {f : UpperEntries n × UpperEntries n → ℝ} {S L : ℝ} (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hGood : ∀ xw ∉ bad, ‖f xw‖ ≤ S*B (largeSiteStart p law γ xw k))
    (hBad : ∀ xw ∈ bad, ‖f xw‖ ≤ L*(1+|xw.2 k|)^q) :
    let μ := conditionalLabelLaw p law label
    ‖∫ xw, f xw ∂μ‖ ≤ S*(∫ xw, B (largeSiteStart p law γ xw k) ∂μ) +
      L*2^q*(μ.real bad + ((2*r-1)‼ : ℝ)*(2/(n:ℝ))^r) := by
  simpa only [mul_one] using norm_integral_siteCoefficient_le_good_bad p law hn label k hp
    (measurable_large_site_start p law γ k) hB hB₀ hC (m := 0) hqr
    (w := fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ => by simp) hbad hS hL
    (fun xw hx => by simpa only [mul_one] using hGood xw hx) hBad

end LevyProbe
