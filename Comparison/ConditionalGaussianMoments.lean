module

public import Comparison.GaussianMoments
public import EntryLaw.VarianceMatching
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! Gaussian coordinate moments under the exact comparison label. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Nat

namespace LevyProbe

/-- The exact conditional even moment of any GOE entry. -/
theorem integral_conditionalLabelLaw_goe_pow_even {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (label : UpperIndex n → Bool) (k : UpperIndex n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) (r : ℕ) :
    (∫ xw, (xw.2 k) ^ (2*r) ∂(conditionalLabelLaw p law label)) =
      ((2*r-1)‼ : ℝ) * (goeCoordinateVariance k : ℝ)^r := by
  calc
    _ = ∫ t : ℝ, t ^ (2*r) ∂(gaussianReal 0 (goeCoordinateVariance k)) := by
      rw [← map_eval_conditionalLabelLaw_goe p law label k hp]
      exact (integral_map (μ := conditionalLabelLaw p law label) (f := fun t : ℝ => t ^ (2*r))
        ((measurable_pi_apply k).comp measurable_snd).aemeasurable (by fun_prop)).symm
    _ = _ := integral_gaussianReal_pow_even _ _

/-- All powers of a conditional GOE entry are integrable. -/
theorem integrable_conditionalLabelLaw_goe_pow {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (label : UpperIndex n → Bool) (k : UpperIndex n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) (r : ℕ) :
    Integrable (fun xw => (xw.2 k)^r) (conditionalLabelLaw p law label) := by
  have h := integrable_gaussianReal_pow 0 (goeCoordinateVariance k) r
  rw [← map_eval_conditionalLabelLaw_goe p law label k hp] at h
  exact (integrable_map_measure (μ := conditionalLabelLaw p law label)
    ((show Measurable (fun t : ℝ => t^r) by fun_prop).aestronglyMeasurable)
    ((measurable_pi_apply k).comp measurable_snd).aemeasurable).mp h

/-- A polynomial Gaussian weight on the exceptional event costs its probability
plus any desired integer inverse power of the size. -/
theorem setIntegral_conditionalLabelLaw_one_add_abs_goe_pow_le {α : ℝ} (p : Cutoffs α)
    (law : EntryLaw α) {n : ℕ} (hn : 0 < n) (label : UpperIndex n → Bool) (k : UpperIndex n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) {m r : ℕ} (hmr : m ≤ 2*r)
    {bad : Set (UpperEntries n × UpperEntries n)} (hbad : MeasurableSet bad) :
    (∫ xw in bad, (1 + |xw.2 k|)^m ∂(conditionalLabelLaw p law label)) ≤
      2^m * ((conditionalLabelLaw p law label).real bad + ((2*r-1)‼ : ℝ) * (2/(n:ℝ))^r) := by
  let μ := conditionalLabelLaw p law label
  have _ : IsProbabilityMeasure μ := cond_isProbabilityMeasure hp.ne'
  let W (xw : UpperEntries n × UpperEntries n) := xw.2 k
  let C : ℝ := 2^m
  let g (xw : UpperEntries n × UpperEntries n) := (1+|W xw|)^m
  let V (xw : UpperEntries n × UpperEntries n) := (W xw)^(2*r)
  have hW : Measurable W := (measurable_pi_apply k).comp measurable_snd
  have hg : Measurable g := by unfold g; fun_prop
  have hEven : Even (2*r) := ⟨r, two_mul r⟩
  have hV₀ (xw : UpperEntries n × UpperEntries n) : 0 ≤ V xw := by
    unfold V
    rw [← hEven.pow_abs]
    positivity
  have hV : Integrable V μ := integrable_conditionalLabelLaw_goe_pow p law label k hp (2*r)
  have hPt (xw : UpperEntries n × UpperEntries n) : g xw ≤ C + C * V xw := by
    by_cases h : |W xw| ≤ 1
    · have hpow : (1+|W xw|)^m ≤ C := pow_le_pow_left₀ (by positivity) (by linarith) _
      exact hpow.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (hV₀ xw)))
    · have hW₁ : 1 ≤ |W xw| := le_of_lt (not_le.mp h)
      have hpow : (1+|W xw|)^m ≤ (2*|W xw|)^m := pow_le_pow_left₀ (by positivity) (by linarith) _
      rw [mul_pow] at hpow
      calc
        g xw ≤ C*|W xw|^m := hpow
        _ ≤ C * |W xw|^(2*r) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW₁ hmr) (by positivity)
        _ ≤ C+C*V xw := by rw [hEven.pow_abs]; exact le_add_of_nonneg_left (by positivity)
  have hdom : Integrable (fun xw => C + C * V xw) μ := (integrable_const C).add (hV.const_mul C)
  have hgi : Integrable g μ := hdom.mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall fun xw => by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g xw by dsimp [g]; positivity)]
    exact hPt xw)
  have hvar : (goeCoordinateVariance k : ℝ) ≤ 2/(n:ℝ) := by
    change (if k.1.1 = k.1.2 then (2 : ℝ) else 1) / (n : ℝ) ≤ 2/(n:ℝ)
    have hn' : 0 ≤ (n : ℝ) := (Nat.cast_pos.mpr hn).le
    exact div_le_div_of_nonneg_right (by split <;> norm_num) hn'
  have hMoment : (∫ xw in bad, V xw ∂μ) ≤ ((2*r-1)‼ : ℝ) * (2/(n:ℝ))^r := by
    calc
      _ ≤ ∫ xw, V xw ∂μ := setIntegral_le_integral hV (Filter.Eventually.of_forall hV₀)
      _ = ((2*r-1)‼ : ℝ) * (goeCoordinateVariance k : ℝ)^r :=
        integral_conditionalLabelLaw_goe_pow_even p law label k hp r
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hvar _) (by positivity)
  change (∫ xw in bad, g xw ∂μ) ≤ C * (μ.real bad + ((2*r-1)‼ : ℝ) * (2/(n:ℝ))^r)
  calc
    _ ≤ ∫ xw in bad, C + C * V xw ∂μ := setIntegral_mono_on hgi.integrableOn hdom.integrableOn hbad fun xw _ => hPt xw
    _ = C * (μ.real bad + ∫ xw in bad, V xw ∂μ) := by
      rw [integral_add (integrable_const C) (hV.const_mul C).integrableOn, integral_const_mul, setIntegral_const]
      simp only [smul_eq_mul, mul_add, mul_comm (μ.real bad) C]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hMoment _) (by positivity)

end LevyProbe
