module

public import Gaussian.DysonRankFilteredDriver
public import Gaussian.ShortRangeCappedWindowFamily
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! Actual uncapped shortened prefixes inherit adaptation from the surviving caps. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace LevyProbe

/-- An ambient measurable function a.e. equal to an augmented-past function
has the same augmented-past measurability. -/
theorem measurable_dysonAugmentedPast_congr {Ω A : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace A] {P : Measure Ω} {m : MeasurableSpace Ω} {f g : Ω → A}
    (hf : Measurable[mΩ] f) (hg : Measurable[dysonAugmentedPast P m] g) (hEq : f =ᵐ[P] g) :
    Measurable[dysonAugmentedPast P m] f := by
  intro E hE
  obtain ⟨_,D,hD,hG⟩ := hg hE
  refine ⟨hf hE,D,hD,?_⟩
  filter_upwards [hEq,hG] with w hw hs
  change (f w ∈ E) ↔ w ∈ D
  rw [hw]
  exact hs

/-- On almost-sure cap survival, every deterministic prefix of the uncapped
path is measurable in the augmented past. The limit uses the increasing cap
index, so it only reads earlier cap prefixes. -/
theorem measurable_dysonAugmentedPast_uncapped_shortened_prefix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (m : ℝ≥0 → MeasurableSpace Ω) {T : ℝ≥0} (γ : ℕ → ℝ)
    {X : Ω → DysonWindowPath (n+1) T}
    {Cap : ℕ → Ω → DysonWindowPath (n+1) T}
    (hX : Measurable X)
    (hPrefix : ∀ (k : ℕ) (r : ℝ≥0) (hr : r ≤ T),
      Measurable[dysonAugmentedPast P (m r)] (fun p =>
        restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (Cap k p))) :
    let hT := NNReal.coe_nonneg T
    let τ (k : ℕ) (p : Ω) :=
      dysonWindowFirstHit hT (dysonAdjacentGapBadSet n (γ k)) (Cap k p)
    (∀ p {k l}, k ≤ l → EqOn (extendDysonWindowPath hT (Cap k p))
      (extendDysonWindowPath hT (Cap l p)) (Icc 0 (τ k p))) →
    (∀ p k, τ k p = T → X p = Cap k p) →
    (∀ᵐ p ∂P, ∃ k, τ k p = T) →
    ∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[dysonAugmentedPast P (m r)] (fun p =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (X p)) := by
  intro hT τ hSame hUncap hSurv r hr
  let h := show (r:ℝ) ≤ T by exact_mod_cast hr
  let c (k : ℕ) (p : Ω) := restrictDysonWindowPath h (Cap k p)
  let U (p : Ω) := restrictDysonWindowPath h (X p)
  let Y (p : Ω) := limUnder atTop (fun k => c k p)
  have hY : Measurable[dysonAugmentedPast P (m r)] Y := by
    let _ : MeasurableSpace Ω := dysonAugmentedPast P (m r)
    have hC (k : ℕ) : Measurable (c k) := hPrefix k r hr
    exact (StronglyMeasurable.limUnder (fun k => (hC k).stronglyMeasurable)).measurable
  have hU : Measurable U := (measurable_restrictDysonWindowPath h).comp hX
  have hEq : U =ᵐ[P] Y := by
    filter_upwards [hSurv] with p hp
    obtain ⟨k,hk⟩ := hp
    have hXk := hUncap p k hk
    have hStable : (fun l => c l p) =ᶠ[atTop] (fun _ => U p) := by
      filter_upwards [eventually_ge_atTop k] with l hl
      apply ContinuousMap.ext
      intro t
      let t' : Icc (0:ℝ) T := ⟨t.val,t.property.1,t.property.2.trans h⟩
      have ht : t'.val ∈ Icc 0 (τ k p) := by rw [hk]; exact t'.property
      have hCap := (hSame p hl ht).symm
      rw [extendDysonWindowPath_of_mem hT _ t'.property,extendDysonWindowPath_of_mem hT _ t'.property] at hCap
      change Cap l p t' = X p t'
      rw [hXk]
      exact hCap
    have hLim : Tendsto (fun l => c l p) atTop (𝓝 (U p)) :=
      tendsto_const_nhds.congr' hStable.symm
    exact hLim.limUnder_eq.symm
  exact measurable_dysonAugmentedPast_congr hU hY hEq

/-- On almost-sure cap survival, every deterministic prefix of the actual
uncapped path is adapted. The limit uses the increasing cap index, so choosing
a cap with a future survival condition never enters the observed prefix. -/
theorem measurable_dysonRankProduct_uncapped_shortened_prefix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (B : Fin (n+1) × Fin (n+1) → ℝ≥0 → Ω → ℝ)
    (x : UpperEntries (n+1)) (s : ℝ≥0) {T : ℝ≥0} (γ : ℕ → ℝ)
    {X : Ω × UpperEntries (n+1) → DysonWindowPath (n+1) T}
    {Cap : ℕ → Ω × UpperEntries (n+1) → DysonWindowPath (n+1) T}
    (hX : Measurable X)
    (hPrefix : ∀ (k : ℕ) (r : ℝ≥0) (hr : r ≤ T), Measurable[dysonRankProductFiltration P B x s r] (fun p =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (Cap k p))) :
    let hT := NNReal.coe_nonneg T
    let τ (k : ℕ) (p : Ω × UpperEntries (n+1)) :=
      dysonWindowFirstHit hT (dysonAdjacentGapBadSet n (γ k)) (Cap k p)
    (∀ p {k l}, k ≤ l → EqOn (extendDysonWindowPath hT (Cap k p))
      (extendDysonWindowPath hT (Cap l p)) (Icc 0 (τ k p))) →
    (∀ p k, τ k p = T → X p = Cap k p) →
    (∀ᵐ p ∂(P.prod (goe (n+1))), ∃ k, τ k p = T) →
    ∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[dysonRankProductFiltration P B x s r] (fun p =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (X p))  :=
  measurable_dysonAugmentedPast_uncapped_shortened_prefix _ γ hX hPrefix

end LevyProbe
