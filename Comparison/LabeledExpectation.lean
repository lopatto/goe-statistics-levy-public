module

public import Reduction.Ensembles
import EntryLaw.LabelAveraging
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Averaging conditional error terms over the labels

Each conditional bound is multiplied by the measure of its label class.
Summing conditional probabilities of any measurable event then gives that
event's original probability, including classes of mass zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace LevyProbe

/-- `gvcompare`: nonzero label classes give conditional probability measures. -/
theorem conditionalLabelLaw_probability {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    (label : UpperIndex n → Bool) (hpos : 0 < jointWithGOE law n (labelClass p label)) :
    IsProbabilityMeasure (conditionalLabelLaw p law label) :=
  cond_isProbabilityMeasure hpos.ne'

/-- `gvcompare`: the conditional law is concentrated on its label class. -/
theorem conditionalLabelLaw_real_labelClass {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    (label : UpperIndex n → Bool) (hpos : 0 < jointWithGOE law n (labelClass p label)) :
    (conditionalLabelLaw p law label).real (labelClass p label) = 1 := by
  change (cond (jointWithGOE law n) (labelClass p label) (labelClass p label)).toReal = 1
  rw [cond_apply_self hpos.ne' (measure_ne_top _ _)]
  exact ENNReal.toReal_one

private theorem sum_labelMass_eq_one {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) (n : ℕ) :
    (∑ l : UpperIndex n → Bool, (jointWithGOE law n).real (labelClass p l)) = 1 := by
  classical
  let μ := jointWithGOE law n
  let w (l : UpperIndex n → Bool) := μ.real (labelClass p l)
  have hlabel (l : UpperIndex n → Bool) :
      w l = w l * ∫ _xw, (1 : ℝ) ∂(conditionalLabelLaw p law l) := by
    by_cases hl : μ (labelClass p l) = 0
    · simp [w, Measure.real, hl]
    · let _ := conditionalLabelLaw_probability p law l (pos_iff_ne_zero.mpr hl)
      simp
  calc
    (∑ l, w l) = ∑ l, w l * ∫ _xw, (1 : ℝ) ∂(conditionalLabelLaw p law l) :=
      Finset.sum_congr rfl fun l _ => hlabel l
    _ = ∫ _xw, (1 : ℝ) ∂μ := (integral_eq_sum_labelClass_mass_mul_conditional p law n
      (integrable_const (1 : ℝ))).symm
    _ = 1 := by simp [μ]

private theorem sum_labelMass_mul_event_eq {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    {s : Set (UpperEntries n × UpperEntries n)} (hs : MeasurableSet s) :
    (∑ l : UpperIndex n → Bool,
      (jointWithGOE law n).real (labelClass p l) * (conditionalLabelLaw p law l).real s) =
        (jointWithGOE law n).real s := by
  simpa only [integral_indicator_const _ hs, smul_eq_mul, mul_one] using
    (integral_eq_sum_labelClass_mass_mul_conditional p law n
      ((integrable_const (1 : ℝ)).indicator hs)).symm

/-- `pdeltaetaincrease`: average a one-sided comparison bound with a constant term and
probability terms for two measurable events. -/
theorem integral_sub_le_of_conditionalLabels {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    {f g : UpperEntries n × UpperEntries n → ℝ} (hf : Integrable f (jointWithGOE law n))
    (hg : Integrable g (jointWithGOE law n))
    {s t : Set (UpperEntries n × UpperEntries n)} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (A B C : ℝ)
    (h : ∀ l : UpperIndex n → Bool, 0 < jointWithGOE law n (labelClass p l) →
      (∫ xw, f xw ∂(conditionalLabelLaw p law l)) - (∫ xw, g xw ∂(conditionalLabelLaw p law l)) ≤
        A + B * (conditionalLabelLaw p law l).real s + C * (conditionalLabelLaw p law l).real t) :
    (∫ xw, f xw ∂(jointWithGOE law n)) - (∫ xw, g xw ∂(jointWithGOE law n)) ≤
      A + B * (jointWithGOE law n).real s + C * (jointWithGOE law n).real t := by
  classical
  let μ := jointWithGOE law n
  let w (l : UpperIndex n → Bool) := μ.real (labelClass p l)
  let ν (l : UpperIndex n → Bool) := conditionalLabelLaw p law l
  rw [integral_eq_sum_labelClass_mass_mul_conditional p law n hf,
    integral_eq_sum_labelClass_mass_mul_conditional p law n hg, ← Finset.sum_sub_distrib]
  change (∑ l, (w l * (∫ xw, f xw ∂ν l) - w l * (∫ xw, g xw ∂ν l))) ≤ _
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ l, w l * (A + B * (ν l).real s + C * (ν l).real t) := by
      refine Finset.sum_le_sum fun l _ => ?_
      by_cases hl : μ (labelClass p l) = 0
      · simp [w, Measure.real, hl]
      · have hw : 0 ≤ w l := ENNReal.toReal_nonneg
        exact mul_le_mul_of_nonneg_left (h l (pos_iff_ne_zero.mpr hl)) hw
    _ = _ := by
      have hterm (l : UpperIndex n → Bool) : w l * (A + B * (ν l).real s + C * (ν l).real t) =
          A * w l + B * (w l * (ν l).real s) + C * (w l * (ν l).real t) := by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [show (∑ l, w l) = 1 from sum_labelMass_eq_one p law n, mul_one,
        show (∑ l, w l * (ν l).real s) = μ.real s from sum_labelMass_mul_event_eq p law hs,
        show (∑ l, w l * (ν l).real t) = μ.real t from sum_labelMass_mul_event_eq p law ht]

/-- `gtestimate`: average a comparison bound with a constant term and
probability terms for two measurable events. -/
theorem abs_integral_sub_le_of_conditionalLabels {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    {f g : UpperEntries n × UpperEntries n → ℝ} (hf : Integrable f (jointWithGOE law n))
    (hg : Integrable g (jointWithGOE law n))
    {s t : Set (UpperEntries n × UpperEntries n)} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (A B C : ℝ)
    (h : ∀ l : UpperIndex n → Bool, 0 < jointWithGOE law n (labelClass p l) →
      |(∫ xw, f xw ∂(conditionalLabelLaw p law l)) - (∫ xw, g xw ∂(conditionalLabelLaw p law l))| ≤
        A + B * (conditionalLabelLaw p law l).real s + C * (conditionalLabelLaw p law l).real t) :
    |(∫ xw, f xw ∂(jointWithGOE law n)) - (∫ xw, g xw ∂(jointWithGOE law n))| ≤
      A + B * (jointWithGOE law n).real s + C * (jointWithGOE law n).real t := by
  have hfg := integral_sub_le_of_conditionalLabels p law hf hg hs ht A B C
    (fun l hl => (abs_le.mp (h l hl)).2)
  have hgf := integral_sub_le_of_conditionalLabels p law hg hf hs ht A B C
    (fun l hl => by linarith [(abs_le.mp (h l hl)).1])
  exact abs_le.mpr ⟨by linarith, hfg⟩

end LevyProbe
