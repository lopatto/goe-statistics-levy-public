module

public import EntryLaw.LabelMoments
import Mathlib.Probability.Moments.Variance

/-! The scalar second-order cancellation in the entry replacement. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyProbe

/-- `t`: the conditional variance time is nonnegative at every size. -/
theorem gaussianTime_nonneg {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) (n : ℕ) :
    0 ≤ gaussianTime p law n := by
  unfold gaussianTime
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
    ENNReal.toReal_nonneg

/-- `apqtwpq`: the one-site GOE variance, with the diagonal factor of two. -/
def goeCoordinateVariance {n : ℕ} (i : UpperIndex n) : ℝ≥0 :=
  ⟨(if i.1.1 = i.1.2 then 2 else 1) / (n : ℝ), by positivity⟩

/-- `apqtwpq`: the GOE coordinate law is unaffected by conditioning on the entry labels. -/
theorem map_eval_conditionalLabelLaw_goe {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (label : UpperIndex n → Bool) (i : UpperIndex n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) :
    (conditionalLabelLaw p law label).map (fun xw => xw.2 i) =
      gaussianReal 0 (goeCoordinateVariance i) := by
  let μ := fun j : UpperIndex n =>
    cond (scaledEntryLaw law n) (labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label j))
  have hpos := labelEntrySet_ne_zero_of_label_pos p law label hp
  let _ : ∀ j, IsProbabilityMeasure (μ j) := fun j => cond_isProbabilityMeasure (hpos j)
  rw [conditionalLabelLaw_eq_pi_prod p law label hpos]
  change ((Measure.pi μ).prod (goe n)).map ((Function.eval i) ∘ Prod.snd) = _
  rw [← Measure.map_map (measurable_pi_apply i) measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul]
  change (Measure.pi (fun j : UpperIndex n => gaussianReal 0 (goeCoordinateVariance j))).map
    (Function.eval i) = _
  exact (measurePreserving_eval _ i).map_eq

/-- `apqtwpq`: the exact conditional second moment before applying Gaussian time. -/
theorem integral_conditionalLabelLaw_goe_sq {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (label : UpperIndex n → Bool) (i : UpperIndex n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) :
    (∫ xw, (xw.2 i) ^ 2 ∂(conditionalLabelLaw p law label)) = (goeCoordinateVariance i : ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := goeCoordinateVariance i)
  rw [variance_eq_integral (show AEMeasurable (fun x : ℝ => x) _ from measurable_id.aemeasurable)] at h
  simp only [integral_id_gaussianReal, sub_zero] at h
  rw [← map_eval_conditionalLabelLaw_goe p law label i hp, integral_map (by fun_prop) (by fun_prop)] at h
  exact h

/-- `apqtwpq`: the conditional variance difference underlying the degree-two terms.
It vanishes off the diagonal at every site with zero large-entry label. -/
theorem integral_conditionalLabelLaw_variance_difference {α : ℝ}
    (p : Cutoffs α) (law : EntryLaw α) {n : ℕ} (hn : 0 < n)
    (label : UpperIndex n → Bool) (i : UpperIndex n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) :
    (∫ xw, (smallPart ((n : ℝ) ^ (-p.ν)) (xw.1 i)) ^ 2 -
      gaussianTime p law n * (xw.2 i) ^ 2 ∂(conditionalLabelLaw p law label)) =
      (if label i then 0 else gaussianTime p law n / n) -
        gaussianTime p law n * (goeCoordinateVariance i : ℝ) := by
  let s := (n : ℝ) ^ (-p.ν)
  let μ := conditionalLabelLaw p law label
  let _ : IsProbabilityMeasure μ := cond_isProbabilityMeasure hp.ne'
  have hs : 0 < s := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have haMeas : Measurable (smallPart s) := by
    unfold smallPart
    exact Measurable.ite (measurableSet_belowCutoff s) measurable_id measurable_const
  have hA : Integrable (fun xw : UpperEntries n × UpperEntries n =>
      (smallPart s (xw.1 i)) ^ 2) μ := by
    have hcoord : Measurable (fun xw : UpperEntries n × UpperEntries n => xw.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    refine (integrable_const (s^2)).mono'
      ((haMeas.comp hcoord).pow_const 2).aestronglyMeasurable <| ae_of_all _ fun xw => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    unfold smallPart
    split
    · rename_i h
      rw [← sq_abs (xw.1 i)]
      exact (sq_le_sq₀ (abs_nonneg _) hs.le).mpr h.le
    · simpa using sq_nonneg s
  have hW : Integrable (fun xw : UpperEntries n × UpperEntries n => (xw.2 i) ^ 2) μ := by
    have hg : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 (goeCoordinateVariance i)) := by
      have h : MemLp id (2 : ℝ≥0∞) (gaussianReal 0 (goeCoordinateVariance i)) :=
        memLp_id_gaussianReal' _ (by simp)
      exact h.integrable_sq
    rw [← map_eval_conditionalLabelLaw_goe p law label i hp] at hg
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp hg
  change (∫ xw, (smallPart s (xw.1 i)) ^ 2 -
    gaussianTime p law n * (xw.2 i) ^ 2 ∂μ) = _
  rw [integral_sub hA (hW.const_mul _), integral_const_mul,
    integral_conditionalLabelLaw_smallPart_sq p law hn label i hp,
    integral_conditionalLabelLaw_goe_sq p law label i hp]

/-- `apqtwpq`: the good-label off-diagonal contribution cancels exactly. -/
theorem integral_conditionalLabelLaw_variance_difference_offdiag_zero {α : ℝ}
    (p : Cutoffs α) (law : EntryLaw α) {n : ℕ} (hn : 0 < n)
    (label : UpperIndex n → Bool) (i : UpperIndex n)
    (hp : 0 < jointWithGOE law n (labelClass p label))
    (hlabel : label i = false) (hi : i.1.1 ≠ i.1.2) :
    (∫ xw, (smallPart ((n : ℝ) ^ (-p.ν)) (xw.1 i)) ^ 2 -
      gaussianTime p law n * (xw.2 i) ^ 2 ∂(conditionalLabelLaw p law label)) = 0 := by
  rw [integral_conditionalLabelLaw_variance_difference p law hn label i hp]
  have hv : (goeCoordinateVariance i : ℝ) = 1 / (n : ℝ) := by
    change (if i.1.1 = i.1.2 then 2 else 1) / (n : ℝ) = _
    simp [hi]
  simp [hlabel, hv, div_eq_mul_inv]

/-- `ugammauestimate2`: independence of the Gaussian array makes the mixed term vanish. -/
theorem integral_conditionalLabelLaw_small_mul_goe_zero {α : ℝ}
    (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    (label : UpperIndex n → Bool) (i : UpperIndex n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) :
    (∫ xw, smallPart ((n : ℝ) ^ (-p.ν)) (xw.1 i) * xw.2 i
      ∂(conditionalLabelLaw p law label)) = 0 := by
  have hgoeMap : (goe n).map (Function.eval i) =
      gaussianReal 0 (goeCoordinateVariance i) := by
    change (Measure.pi (fun j : UpperIndex n => gaussianReal 0 (goeCoordinateVariance j))).map
      (Function.eval i) = _
    exact (measurePreserving_eval _ i).map_eq
  have hmean : (∫ w : UpperEntries n, w i ∂(goe n)) = 0 := by
    calc
      _ = ∫ x : ℝ, x ∂((goe n).map (Function.eval i)) :=
        (integral_map (μ := goe n)
          (show Measurable (Function.eval i : UpperEntries n → ℝ) from measurable_pi_apply i).aemeasurable
          (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable).symm
      _ = _ := by rw [hgoeMap, integral_id_gaussianReal]
  let μ := fun j : UpperIndex n =>
    cond (scaledEntryLaw law n) (labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label j))
  let _ : ∀ j, IsProbabilityMeasure (μ j) := fun j =>
    cond_isProbabilityMeasure (labelEntrySet_ne_zero_of_label_pos p law label hp j)
  rw [conditionalLabelLaw_eq_pi_prod p law label (labelEntrySet_ne_zero_of_label_pos p law label hp)]
  change (∫ xw, _ ∂((Measure.pi μ).prod (goe n))) = _
  rw [integral_prod_mul (fun x : UpperEntries n => smallPart ((n : ℝ) ^ (-p.ν)) (x i))
    (fun w : UpperEntries n => w i), hmean, mul_zero]

/-- `expectationpsiapqtwpq`: the variance discrepancy is bounded by \(2t/N\) on
the union of the large-label sites and the diagonal, and vanishes elsewhere. -/
theorem abs_integral_conditionalLabelLaw_variance_difference_le {α : ℝ}
    (p : Cutoffs α) (law : EntryLaw α) {n : ℕ} (hn : 0 < n)
    (label : UpperIndex n → Bool) (i : UpperIndex n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) :
    |∫ xw, (smallPart ((n : ℝ) ^ (-p.ν)) (xw.1 i)) ^ 2 -
      gaussianTime p law n * (xw.2 i) ^ 2 ∂(conditionalLabelLaw p law label)| ≤
        if label i = true ∨ i.1.1 = i.1.2 then 2 * (gaussianTime p law n / n) else 0 := by
  rw [integral_conditionalLabelLaw_variance_difference p law hn label i hp]
  have hvar (k : ℝ) (h : (if i.1.1 = i.1.2 then 2 else 1 : ℝ) = k) :
      (goeCoordinateVariance i : ℝ) = k / (n : ℝ) := by
    change (if i.1.1 = i.1.2 then 2 else 1 : ℝ) / (n : ℝ) = _
    rw [h]
  let t := gaussianTime p law n / (n : ℝ)
  have ht : 0 ≤ t := div_nonneg (gaussianTime_nonneg p law n) (Nat.cast_nonneg _)
  have htwo : gaussianTime p law n * (2 / (n : ℝ)) = 2 * t := by
    dsimp only [t]
    ring
  have hone : gaussianTime p law n * (1 / (n : ℝ)) = t := by
    dsimp only [t]
    ring
  change |(if label i = true then 0 else t) -
    gaussianTime p law n * (goeCoordinateVariance i : ℝ)| ≤
      if label i = true ∨ i.1.1 = i.1.2 then 2 * t else 0
  have htwo' : 0 ≤ 2 * t := mul_nonneg (by norm_num) ht
  have hlt : t ≤ 2 * t := by linarith
  by_cases hd : i.1.1 = i.1.2
  · rw [hvar 2 (ite_eq_left hd), htwo]
    cases label i
    · simp [hd, show t - 2 * t = -t by ring, abs_of_nonneg ht, hlt]
    · simp [hd, abs_of_nonneg htwo']
  · rw [hvar 1 (ite_eq_right hd), hone]
    cases label i
    · simp [hd]
    · simp [abs_of_nonneg ht, hlt]

end LevyProbe
