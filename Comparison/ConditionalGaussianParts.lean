module

public import Comparison.GaussianParts
public import EntryLaw.VarianceMatching
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian integration by parts under a fixed entry label

Replacing one coordinate of a product array by an independent draw from its
original coordinate law preserves the array law. Fubini then lifts scalar
Gaussian integration by parts without making a choice of conditional density.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace LevyProbe

private theorem measurable_update_array {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) :
    Measurable (fun p : (ι → ℝ) × ℝ => Function.update p.1 k p.2) := by
  apply measurable_pi_iff.2
  intro i
  by_cases h : i = k
  · subst i
    simpa only [Function.update_self] using measurable_snd
  · simpa only [Function.update_of_ne h, Function.comp_def] using (measurable_pi_apply i).comp measurable_fst

/-- Resampling one coordinate of a finite product from the corresponding
marginal preserves the product measure. -/
theorem measurePreserving_update_array {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (k : ι) :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ => Function.update p.1 k p.2)
      ((Measure.pi ν).prod (ν k)) (Measure.pi ν) := by
  refine ⟨measurable_update_array k, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  have hpre : (fun p : (ι → ℝ) × ℝ => Function.update p.1 k p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s k Set.univ)) ×ˢ s k := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i = k
        · subst i
          simp
        · simpa only [Function.update_of_ne hi] using h i
      · simpa only [Function.update_self] using h k
    · rintro ⟨h, hk⟩ i
      by_cases hi : i = k
      · subst i
        simpa only [Function.update_self] using hk
      · simpa only [Function.update_of_ne hi] using h i
  rw [Measure.map_apply (measurable_update_array k) (.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi]
  have htail : (∏ i ∈ Finset.univ.erase k, ν i (Function.update s k Set.univ i)) =
      ∏ i ∈ Finset.univ.erase k, ν i (s i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  calc
    (∏ i, ν i (Function.update s k Set.univ i)) * ν k (s k) =
        (∏ i ∈ Finset.univ.erase k, ν i (s i)) * ν k (s k) := by
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ (fun i => ν i (Function.update s k Set.univ i))
        (Finset.mem_univ k), Function.update_self, measure_univ, one_mul, htail]
    _ = _ := by
      rw [mul_comm]
      exact Finset.mul_prod_erase Finset.univ (fun i => ν i (s i)) (Finset.mem_univ k)

/-- Resampling one coordinate also preserves a product with independent auxiliary data. -/
theorem measurePreserving_update_second {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (k : ι) :
    MeasurePreserving (fun p : (Ω × (ι → ℝ)) × ℝ => (p.1.1, Function.update p.1.2 k p.2))
      ((μ.prod (Measure.pi ν)).prod (ν k)) (μ.prod (Measure.pi ν)) := by
  let update (p : (ι → ℝ) × ℝ) := Function.update p.1 k p.2
  have hU : MeasurePreserving update ((Measure.pi ν).prod (ν k)) (Measure.pi ν) :=
    measurePreserving_update_array ν k
  have hProduct : MeasurePreserving (Prod.map id update) (μ.prod ((Measure.pi ν).prod (ν k)))
      (μ.prod (Measure.pi ν)) := by
    refine ⟨measurable_id.prodMap hU.measurable, ?_⟩
    rw [← Measure.map_prod_map μ ((Measure.pi ν).prod (ν k)) measurable_id hU.measurable,
      Measure.map_id, hU.map_eq]
  exact hProduct.comp (measurePreserving_prodAssoc μ (Measure.pi ν) (ν k))

/-- Integration by parts in one Gaussian coordinate of a finite product,
with an independent auxiliary variable. -/
theorem integral_mul_gaussian_coordinate {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (k : ι) {v : NNReal}
    (hν : ν k = gaussianReal 0 v) (hv : v ≠ 0) {f f' : Ω × (ι → ℝ) → ℝ}
    (hf : Measurable f) (hf' : Measurable f') {C C' : ℝ}
    (hC : ∀ p, ‖f p‖ ≤ C) (hC' : ∀ p, ‖f' p‖ ≤ C')
    (hderiv : ∀ x w t, HasDerivAt (fun s => f (x, Function.update w k s))
      (f' (x, Function.update w k t)) t) :
    (∫ p, p.2 k * f p ∂(μ.prod (Measure.pi ν))) =
      (v : ℝ) * ∫ p, f' p ∂(μ.prod (Measure.pi ν)) := by
  let M := μ.prod (Measure.pi ν)
  let σ := ν k
  let rep (p : (Ω × (ι → ℝ)) × ℝ) := (p.1.1, Function.update p.1.2 k p.2)
  let g (p : Ω × (ι → ℝ)) := p.2 k * f p
  have hrep : MeasurePreserving rep (M.prod σ) M := measurePreserving_update_second μ ν k
  have hk : Integrable (id : ℝ → ℝ) σ := by
    change Integrable (id : ℝ → ℝ) (ν k)
    rw [hν]
    exact memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hk₀ : Integrable (fun w : ι → ℝ => w k) (Measure.pi ν) :=
    (measurePreserving_eval (μ := ν) k).integrable_comp_of_integrable hk
  have hk₁ : Integrable (fun p : Ω × (ι → ℝ) => p.2 k) M := hk₀.comp_snd μ
  have hkm : Measurable (fun p : Ω × (ι → ℝ) => p.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  have hg : Integrable g M := by
    refine (hk₁.norm.mul_const C).mono' (hkm.mul hf).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    unfold g
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC p) (norm_nonneg _)
  have hF' : Integrable f' M :=
    (integrable_const C').mono' hf'.aestronglyMeasurable (ae_of_all _ hC')
  have hcomp := hrep.integrable_comp_of_integrable hg
  have hcomp' := hrep.integrable_comp_of_integrable hF'
  have hmap : (∫ p, g p ∂M) = ∫ p, g (rep p) ∂(M.prod σ) := by
    have hm : AEStronglyMeasurable g ((M.prod σ).map rep) := by
      rw [hrep.map_eq]
      exact hg.aestronglyMeasurable
    simpa only [hrep.map_eq] using integral_map hrep.measurable.aemeasurable hm
  have hmap' : (∫ p, f' p ∂M) = ∫ p, f' (rep p) ∂(M.prod σ) := by
    have hm : AEStronglyMeasurable f' ((M.prod σ).map rep) := by
      rw [hrep.map_eq]
      exact hF'.aestronglyMeasurable
    simpa only [hrep.map_eq] using integral_map hrep.measurable.aemeasurable hm
  have hFub : (∫ p, g (rep p) ∂(M.prod σ)) = ∫ x, ∫ t, t * f (rep (x,t)) ∂σ ∂M := by
    have hs : ∀ p, g (rep p) = p.2 * f (rep p) := by intro p; simp [g, rep]
    simpa only [Function.uncurry, Function.comp_def, hs] using
      (integral_integral (f := fun x t => g (rep (x,t))) hcomp).symm
  have hFub' : (∫ p, f' (rep p) ∂(M.prod σ)) = ∫ x, ∫ t, f' (rep (x,t)) ∂σ ∂M :=
    (integral_integral (f := fun x t => f' (rep (x,t))) hcomp').symm
  have hP (x : Ω × (ι → ℝ)) : (∫ t, t * f (rep (x,t)) ∂σ) =
      (v : ℝ) * ∫ t, f' (rep (x,t)) ∂σ := by
    change (∫ t, t * f (rep (x,t)) ∂(ν k)) = (v : ℝ) * ∫ t, f' (rep (x,t)) ∂(ν k)
    rw [hν]
    exact integral_mul_gaussianReal_eq_variance_mul_integral_of_bounded hv
      (hderiv x.1 x.2) (fun t => hC (rep (x,t))) (fun t => hC' (rep (x,t)))
  change (∫ p, g p ∂M) = (v : ℝ) * ∫ p, f' p ∂M
  rw [hmap, hmap', hFub, hFub']
  simp_rw [hP, integral_const_mul]

/-- `gawestimatef2`: conditional Gaussian integration by parts in an actual
upper entry of the GOE, including its doubled diagonal variance. -/
theorem integral_conditionalLabelLaw_goe_mul_eq_variance_mul {α : ℝ} {n : ℕ} (hn : 0 < n)
    (p : Cutoffs α) (law : EntryLaw α) (label : UpperIndex n → Bool)
    (hlabel : 0 < jointWithGOE law n (labelClass p label)) (k : UpperIndex n)
    {f f' : UpperEntries n × UpperEntries n → ℝ} (hf : Measurable f) (hf' : Measurable f')
    {C C' : ℝ} (hC : ∀ xw, ‖f xw‖ ≤ C) (hC' : ∀ xw, ‖f' xw‖ ≤ C')
    (hderiv : ∀ x w t, HasDerivAt (fun s => f (x, Function.update w k s))
      (f' (x, Function.update w k t)) t) :
    (∫ xw, xw.2 k * f xw ∂(conditionalLabelLaw p law label)) =
      (goeCoordinateVariance k : ℝ) * ∫ xw, f' xw ∂(conditionalLabelLaw p law label) := by
  have hpos := labelEntrySet_ne_zero_of_label_pos p law label hlabel
  let μ (l : UpperIndex n) := cond (scaledEntryLaw law n)
    (labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label l))
  let _ : ∀ l, IsProbabilityMeasure (μ l) := fun l => cond_isProbabilityMeasure (hpos l)
  let ν (l : UpperIndex n) := gaussianReal 0 (goeCoordinateVariance l)
  let _ : ∀ l, IsProbabilityMeasure (ν l) := fun _ => by dsimp [ν]; infer_instance
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hvar : goeCoordinateVariance k ≠ 0 := by
    apply NNReal.coe_ne_zero.mp
    change ((if k.1.1 = k.1.2 then (2 : ℝ) else 1) / (n : ℝ)) ≠ 0
    split <;> positivity
  rw [conditionalLabelLaw_eq_pi_prod p law label hpos]
  exact integral_mul_gaussian_coordinate (Measure.pi μ) ν k rfl hvar hf hf' hC hC' hderiv

end LevyProbe
