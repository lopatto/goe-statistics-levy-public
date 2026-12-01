module

public import Gaussian.ShortRangeParticleKernelMap
public import Gaussian.TruncatedCauchyTimeProfile
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! Borel events for actual squared time averages across finitely many ranks. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace LevyProbe

/-- The actual cutoff kernel's squared average is a Borel random
variable on the strictly positive comparison interval. -/
theorem measurable_shortRange_cutoff_squared_average
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {last : ℝ}
    (path : Ω → ShortRangeParticlePath n 0 last) (hPath : Measurable path)
    (left right radius : ℕ) {scale : ℝ} (hScale : 0 ≤ scale)
    (i j : Fin n) (mesh ξ : ℝ) {density cutoff : ℝ≥0}
    (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ last) :
    let U (ω : Ω) := shortRangeRatePathKernel (shortRangeParticleRatePath left right radius scale (path ω))
    Measurable (fun ω => (∫ t in a..b, (U ω 0 t i j - mesh*
      truncatedCauchyLebesgueDensity (Real.toNNReal t) density cutoff ξ)^2)/(b-a)) := by
  intro U
  let ζ (t : ℝ) := mesh*truncatedCauchyLebesgueDensity (Real.toNNReal (max a t)) density cutoff ξ
  let H (q : Ω × ℝ) := (shortRangeMeasurableParticleKernel left right radius scale i j
    (path q.1,(0,q.2)) - ζ q.2)^2
  have hζ : Continuous ζ := by
    apply Continuous.const_mul
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (hasDerivAt_truncatedCauchyLebesgueDensity (ha.trans_le (le_max_left a t))
      hDensity hCutoff ξ).continuousAt.comp (continuous_const.max continuous_id).continuousAt
  have hH : Measurable H := by
    unfold H
    exact (((measurable_shortRangeMeasurableParticleKernel left right radius scale i j).comp
      ((hPath.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))).sub
      (hζ.measurable.comp measurable_snd)).pow_const 2
  have hIntegrand (ω : Ω) (t : ℝ) (ht : t ∈ uIcc a b) :
      (U ω 0 t i j - mesh*truncatedCauchyLebesgueDensity (Real.toNNReal t) density cutoff ξ)^2 =
      H (ω,t) := by
    rw [uIcc_of_le hab] at ht
    have hT : (0,t) ∈ shortRangeTimeTriangle 0 last := ⟨le_rfl,ha.le.trans ht.1,ht.2.trans hb⟩
    unfold H ζ
    rw [shortRangeMeasurableParticleKernel_apply left right radius hScale (path ω) hT i j,
      max_eq_right ht.1]
  have hEq (ω : Ω) : (∫ t in a..b, (U ω 0 t i j - mesh*
      truncatedCauchyLebesgueDensity (Real.toNNReal t) density cutoff ξ)^2) =
      ∫ t in Ioc a b, H (ω,t) := by
    rw [← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_congr (hIntegrand ω)
  simp_rw [hEq]
  exact (hH.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a b))).measurable.div_const _

/-- The original common good set and the finitely many rank-section
failures give a Borel good event for all required averages. -/
theorem exists_shortRange_cutoff_all_averages_event
    {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (pairs : Finset α) (f : α → Ω → ℝ) (hF : ∀ k ∈ pairs, Measurable (f k))
    (good : Set Ω) (hGood : MeasurableSet good)
    {ε₀ ε : ℝ≥0∞} (hProb : P goodᶜ ≤ ε₀)
    (threshold : ℝ) (hSection : ∀ k ∈ pairs, P (good ∩ {ω | threshold < f k ω}) ≤ ε) :
    ∃ G : Set Ω, MeasurableSet G ∧ G ⊆ good ∧
      P Gᶜ ≤ ε₀+(pairs.card:ℝ≥0∞)*ε ∧
      ∀ ω ∈ G, ∀ k ∈ pairs, f k ω ≤ threshold := by
  let bad (k : α) : Set Ω := good ∩ {ω | threshold < f k ω}
  let failures := ⋃ k ∈ pairs, bad k
  let G := good \ failures
  have hBad : ∀ k ∈ pairs, MeasurableSet (bad k) := fun k hk => hGood.inter (measurableSet_lt measurable_const (hF k hk))
  have hFailures : MeasurableSet failures := pairs.measurableSet_biUnion hBad
  refine ⟨G,hGood.diff hFailures,sdiff_subset,?_,?_⟩
  · have hSubset : Gᶜ ⊆ goodᶜ ∪ failures := by
      intro w hw
      by_cases hg : w ∈ good
      · exact Or.inr (by by_contra hf; exact hw ⟨hg,hf⟩)
      · exact Or.inl hg
    have hSum : P failures ≤ (pairs.card:ℝ≥0∞)*ε := calc
      _ ≤ ∑ k ∈ pairs, P (bad k) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ pairs, ε := Finset.sum_le_sum hSection
      _ = _ := by simp [nsmul_eq_mul]
    exact (measure_mono hSubset).trans ((measure_union_le _ _).trans (add_le_add hProb hSum))
  · intro ω hω k hk
    refine le_of_not_gt fun h => hω.2 ?_
    exact mem_iUnion₂.mpr ⟨k,hk,hω.1,h⟩

end LevyProbe
