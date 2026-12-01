module

public import Comparison.ConditionalGaussianParts

/-! Product-coordinate factorization for the labeled one-site expansion. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace LevyProbe

/-- A measurable coefficient that ignores the resampled coordinate factors
from any measurable function of that coordinate. -/
theorem integral_mul_update_second_invariant {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (k : ι)
    {f : Ω × (ι → ℝ) → ℝ} {g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hinv : ∀ x w t, f (x, Function.update w k t) = f (x,w)) :
    (∫ p, f p * g (p.2 k) ∂(μ.prod (Measure.pi ν))) =
      (∫ p, f p ∂(μ.prod (Measure.pi ν))) * (∫ t, g t ∂(ν k)) := by
  let M := μ.prod (Measure.pi ν)
  let rep (p : (Ω × (ι → ℝ)) × ℝ) := (p.1.1, Function.update p.1.2 k p.2)
  have hrep : MeasurePreserving rep (M.prod (ν k)) M := measurePreserving_update_second μ ν k
  let q (p : Ω × (ι → ℝ)) := f p * g (p.2 k)
  have hq : Measurable q := hf.mul (hg.comp ((measurable_pi_apply k).comp measurable_snd))
  calc
    (∫ p, q p ∂M) = ∫ p, q (rep p) ∂(M.prod (ν k)) := by
      simpa only [hrep.map_eq] using integral_map (μ := M.prod (ν k))
        hrep.measurable.aemeasurable hq.aestronglyMeasurable
    _ = ∫ p, f p.1 * g p.2 ∂(M.prod (ν k)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => by simp only [q, rep, hinv, Function.update_self]
    _ = _ := integral_prod_mul f g

/-- The same factorization for a coordinate of the first array in a product. -/
theorem integral_mul_update_first_invariant {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (k : ι)
    {f : (ι → ℝ) × Ω → ℝ} {g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hinv : ∀ w x t, f (Function.update w k t,x) = f (w,x)) :
    (∫ p, f p * g (p.1 k) ∂((Measure.pi ν).prod μ)) =
      (∫ p, f p ∂((Measure.pi ν).prod μ)) * (∫ t, g t ∂(ν k)) := by
  have h := integral_mul_update_second_invariant μ ν k (hf.comp measurable_swap) hg
    (fun x w t => hinv w x t)
  simpa only [Function.comp_def, Prod.fst_swap, ← integral_prod_swap (μ := Measure.pi ν) (ν := μ)] using h

/-- Factor out a Gaussian entry from a labeled coefficient which ignores that entry. -/
theorem integral_conditionalLabelLaw_mul_goe_coordinate {α : ℝ} (p : Cutoffs α)
    (law : EntryLaw α) {n : ℕ} (label : UpperIndex n → Bool)
    (hp : 0 < jointWithGOE law n (labelClass p label)) (k : UpperIndex n)
    {f : UpperEntries n × UpperEntries n → ℝ} {g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hinv : ∀ x w t, f (x, Function.update w k t) = f (x,w)) :
    (∫ xw, f xw * g (xw.2 k) ∂(conditionalLabelLaw p law label)) =
      (∫ xw, f xw ∂(conditionalLabelLaw p law label)) *
        (∫ t, g t ∂(gaussianReal 0 (goeCoordinateVariance k))) := by
  have hpos := labelEntrySet_ne_zero_of_label_pos p law label hp
  let μ (l : UpperIndex n) := cond (scaledEntryLaw law n)
    (labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label l))
  let _ : ∀ l, IsProbabilityMeasure (μ l) := fun l => cond_isProbabilityMeasure (hpos l)
  let ν (l : UpperIndex n) := gaussianReal 0 (goeCoordinateVariance l)
  let _ : ∀ l, IsProbabilityMeasure (ν l) := fun _ => by dsimp [ν]; infer_instance
  rw [conditionalLabelLaw_eq_pi_prod p law label hpos]
  exact integral_mul_update_second_invariant (Measure.pi μ) ν k hf hg hinv

/-- Factor out a heavy-tailed entry from a labeled coefficient which ignores it. -/
theorem integral_conditionalLabelLaw_mul_entry_coordinate {α : ℝ} (p : Cutoffs α)
    (law : EntryLaw α) {n : ℕ} (label : UpperIndex n → Bool)
    (hp : 0 < jointWithGOE law n (labelClass p label)) (k : UpperIndex n)
    {f : UpperEntries n × UpperEntries n → ℝ} {g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hinv : ∀ x w t, f (Function.update x k t,w) = f (x,w)) :
    (∫ xw, f xw * g (xw.1 k) ∂(conditionalLabelLaw p law label)) =
      (∫ xw, f xw ∂(conditionalLabelLaw p law label)) *
        (∫ t, g t ∂(cond (scaledEntryLaw law n)
          (labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label k)))) := by
  have hpos := labelEntrySet_ne_zero_of_label_pos p law label hp
  let μ (l : UpperIndex n) := cond (scaledEntryLaw law n)
    (labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label l))
  let _ : ∀ l, IsProbabilityMeasure (μ l) := fun l => cond_isProbabilityMeasure (hpos l)
  rw [conditionalLabelLaw_eq_pi_prod p law label hpos]
  exact integral_mul_update_first_invariant (goe n) μ k hf hg hinv

end LevyProbe
