module

import Reduction.Transfer
import Reduction.Realizations
import Gaussian.Boundary
import Gaussian.GOEUniversality
import Gaussian.GOEFlow
import Gaussian.GOEDecimationCompact
import Gaussian.EntryEstimate
import Gaussian.EntryApplication
import Limiting.BoundaryContinuity
import Local.BulkLocal
import Comparison.Partitions
import Comparison.Poisson
import Comparison.IntegratedTrace
import Comparison.RemoveSmoothing
import Comparison.TraceComparison
import Comparison.BootstrapDescent
import Comparison.GreenDerivative

/-!
# Section 3 reduction

This module derives the two principal statements from the Section 3 estimates.
`Solution` supplies the proved estimates to the reductions.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace LevyProbe

/-- The results from other works used in the Section 3 reduction: the isotropic local
law of Bourgade–Huang–Yau and the fixed-energy Gaussian-flow comparison of
Landon–Sosoe–Yau. Both are proved in this development, as `isotropicGaussianLaw` and
`gaussianFlowAtZero_lsy`. -/
structure SectionThreeInvoked : Prop where
  bhyIsotropic : IsotropicGaussianLaw
  lsy : GaussianFlowAtZero

/-- The near-zero local law used by the Section 3 reduction, proved as
`smallLocal_via_weightedAngularBranch`. -/
structure SectionThreeManuscript : Prop where
  smallLocal : SmallLocal

/-- `localalpha12`, `localsmallalpha3`: passage to a smaller energy interval. -/
theorem removalLocal_restrict {α : ℝ} {p : Cutoffs α} {law : EntryLaw α}
    {K₁ K₂ : Set ℝ} (hK : K₁ ⊆ K₂) {q height rate : ℝ} {power : ℝ → ℝ}
    (h : RemovalLocalLaw p law K₂ q height rate power) :
    RemovalLocalLaw p law K₁ q height rate power := by
  obtain ⟨C, hC, n₀, h⟩ := h
  refine ⟨C, hC, n₀, fun n hn hpos => ⟨?_, ?_⟩⟩
  · refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)) (h n hn hpos).1
    rintro x ⟨E, η, ⟨hE, hη, hlow, hhigh⟩, hb⟩
    exact ⟨E, η, ⟨hK hE, hη, hlow, hhigh⟩, hb⟩
  · refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)) (h n hn hpos).2
    rintro x ⟨E, η, i, ⟨hE, hη, hlow, hhigh⟩, hb⟩
    exact ⟨E, η, i, ⟨hK hE, hη, hlow, hhigh⟩, hb⟩

/-- `estimategijrijtij`: endpoint one inherits the simultaneous interpolation bounds. -/
theorem nearEntries_of_interpolation {α : ℝ} {p : Cutoffs α} {law : EntryLaw α}
    {K : Set ℝ} {σ : ℝ} (h : NearInterpolation p law K σ) :
    NearEntries (levySequence law) K σ := by
  intro ε D hε hD
  obtain ⟨C, hC, n₀, hnear⟩ := h ε D hε hD
  refine ⟨C, hC, n₀, fun n hn hnpos => ?_⟩
  let bad : Set (UpperEntries n) := {x | ∃ E η i j,
    E ∈ K ∧ 0 < η ∧ Real.rpow n (σ-1) ≤ η ∧
    ‖resolventEntry x i j E η‖ > Real.rpow n ε}
  have hbad : IsOpen bad := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨E, η, i, j, hE, hη, hscale, hlarge⟩
    have hc : Continuous (fun y : UpperEntries n => ‖resolventEntry y i j E η‖) :=
      (continuous_resolventEntry i j E η hη.ne').norm
    refine mem_of_superset ((isOpen_Ioi.preimage hc).mem_nhds hlarge) ?_
    intro y hy
    exact ⟨E, η, i, j, hE, hη, hscale, hy⟩
  change ((levySequence law n) bad).toReal ≤ _
  rw [← jointWithGOE_map_fst law n, Measure.map_apply measurable_fst hbad.measurableSet]
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)) (hnear n hn hnpos)
  rintro xw ⟨E, η, i, j, hE, hη, hscale, hlarge⟩
  exact ⟨E, η, i, j, 1, hE, hη, hscale, ⟨zero_le_one, le_rfl⟩, by
    simpa only [interpolate_one] using hlarge⟩

/-- `estimategijrijtij`: use the entry estimates at the exact height required for
the eigenvector argument, on any subwindow. -/
theorem nearDiagonal_of_nearEntries {α : ℝ} {law : EntryLaw α} {K₁ K₂ : Set ℝ}
    (hK : K₁ ⊆ K₂)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → NearEntries (levySequence law) K₂ ε) :
    NearDiagonalBound (levySequence law) K₁ := by
  intro ε D hε hε₁ hD
  obtain ⟨C, hC, n₀, hbound⟩ := h ε hε hε₁ ε D hε hD
  refine ⟨C, hC, n₀, fun n hn hnpos => ?_⟩
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)) (hbound n hn hnpos)
  rintro x ⟨E, hE, i, hb⟩
  exact ⟨E, Real.rpow n (ε - 1), i, i, hK hE,
    Real.rpow_pos_of_pos (by exact_mod_cast hnpos) _, le_rfl, hb⟩

/-- The entry and interpolation estimates on the same comparison window. -/
private theorem nearEstimatesOnWindow (bhy : IsotropicGaussianLaw)
    {α : ℝ} (ha : 0 < α) (hb : α < 2) (p : Cutoffs α) (law : EntryLaw α)
    {lo hi q height rate : ℝ} {power : ℝ → ℝ}
    (hlohi : lo < hi) (hh : 0 < height) (hrate : 0 < rate)
    (hq : (2-α)*p.ν < q) (hq₁ : q < 1)
    (boundary : BoundaryRegular α (Icc lo hi))
    (localLaw : RemovalLocalLaw p law (Icc lo hi) q height rate power)
    {lo' hi' : ℝ} (hlo' : lo < lo') (hwindow : lo' < hi') (hhi' : hi' < hi)
    (σ : ℝ) (hσ : 0 < σ) (hσ₁ : σ < 1) :
    NearEntries (perturbedLaw p law) (Icc lo' hi') σ ∧ NearInterpolation p law (Icc lo' hi') σ := by
  have h := nearEntries_perturbed_of_gaussianEntryEstimate (gaussianEntryEstimate_of_isotropic bhy)
    ha hb p law hlohi hh hrate hq hq₁ boundary localLaw hlo' hwindow hhi' hσ hσ₁
  exact ⟨h, nearInterpolation_of_greenComparison greenComparison α p law lo' hi' σ ha hb hσ.le h⟩

/-- `estimategijrijtij`: delocalization uses the Gaussian entry estimate and
comparison on a smaller window. -/
theorem delocalizedOnWindow (bhy : IsotropicGaussianLaw)
    {α : ℝ} (ha : 0 < α) (hb : α < 2) (p : Cutoffs α) (law : EntryLaw α)
    {lo hi q height rate : ℝ} {power : ℝ → ℝ}
    (hlohi : lo < hi) (hh : 0 < height) (hrate : 0 < rate)
    (hq : (2-α)*p.ν < q) (hq₁ : q < 1)
    (boundary : BoundaryRegular α (Icc lo hi))
    (localLaw : RemovalLocalLaw p law (Icc lo hi) q height rate power)
    {lo' hi' : ℝ} (hlo' : lo < lo') (hwindow : lo' < hi') (hhi' : hi' < hi)
    {K : Set ℝ} (hK : K ⊆ Ioo lo' hi') : Delocalized (levySequence law) K := by
  apply delocalized_of_nearDiagonalBound (fun n => levyProbability law n)
  apply nearDiagonal_of_nearEntries (hK.trans Ioo_subset_Icc_self)
  intro σ hσ hσ₁
  exact nearEntries_of_interpolation (nearEstimatesOnWindow bhy ha hb p law hlohi hh hrate hq hq₁
    boundary localLaw hlo' hwindow hhi' σ hσ hσ₁).2

/-- The common Section 3 reduction after choosing the cutoffs and a containing
local-law window. The tests and the radius are independent of matrix size. -/
theorem reduceOnWindow (ext : SectionThreeInvoked)
    {α : ℝ} (ha : 0 < α) (hb : α < 2) (p : Cutoffs α) (law : EntryLaw α)
    {lo hi q height rate : ℝ} {power : ℝ → ℝ}
    (hlohi : lo < hi) (hh : 0 < height) (hrate : 0 < rate)
    (hq : (2-α)*p.ν < q) (hq₁ : q < 1)
    (boundary : BoundaryRegular α (Icc lo hi))
    (localLaw : RemovalLocalLaw p law (Icc lo hi) q height rate power)
    {lo' hi' : ℝ} (hlo' : lo < lo') (hwindow : lo' < hi') (hhi' : hi' < hi)
    {K : Set ℝ} (hK : K ⊆ Ioo lo' hi') :
    Delocalized (levySequence law) K ∧
      ∀ E ∈ K, FixedEnergyUniversal (levySequence law) (fun _ => density α) E := by
  have estimates := nearEstimatesOnWindow ext.bhyIsotropic ha hb p law hlohi hh hrate hq hq₁
    boundary localLaw hlo' hwindow hhi'
  have nearV σ hσ hσ₁ := (estimates σ hσ hσ₁).1
  have both σ hσ hσ₁ := (estimates σ hσ hσ₁).2
  have nearH σ hσ hσ₁ := nearEntries_of_interpolation (both σ hσ hσ₁)
  have trace := traceComparison_of_greenComparison greenComparison α p law lo' hi' ha hb both
  have probH n := levyProbability law n
  have probV n := perturbedProbability p law n
  refine ⟨delocalized_of_nearDiagonalBound probH
    (nearDiagonal_of_nearEntries (hK.trans Ioo_subset_Icc_self) nearH), ?_⟩
  intro E hE
  have hE' := hK hE
  have hEouter : E ∈ Ioo lo hi := ⟨hlo'.trans hE'.1, hE'.2.trans hhi'⟩
  have positive := (boundary E (Ioo_subset_Icc_self hEouter)).1
  have vUniv := fixedEnergyUniversal_perturbed_of_removalLocalLaw
    (generalGaussianFlow_of_gaussianFlowAtZero ext.lsy) finiteEmpirical_subordinationBoundary
    goeCompactBound_unconditional ha hb p law hh hrate hq hq₁ boundary localLaw hEouter
  have ord := ordinaryTransfer poissonProductIdentity integratedTraceComparison removePoissonSmoothing
    probH probV hE' positive nearH nearV trace
  exact universalityTransfer vUniv (factorialTransfer partitionExpansion probH probV ord)

/-- `alpha12`: choose both containing windows on the same side of zero. -/
private theorem withBulkReductionWindow {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (law : EntryLaw α)
    (lo hi : ℝ) (hK : lo ≤ hi) (h0 : 0 ∉ Icc lo hi) {P : Prop}
    (reduce : ∀ (p : Cutoffs α) (l u q height rate : ℝ),
      l < u → 0 < height → 0 < rate → (2-α)*p.ν < q → q < 1 →
      BoundaryRegular α (Icc l u) → RemovalLocalLaw p law (Icc l u) q height rate (fun _ => 30/(α-1)) →
      ∀ l' u' : ℝ, l < l' → l' < u' → u' < u → Icc lo hi ⊆ Ioo l' u' → P) : P := by
  have ha : 0 < α := by linarith
  let p := Classical.choice (exists_cutoffs ha hα₂)
  have hν := p.ρ_pos.trans p.ρ_lt_ν
  have hq : (2-α)*p.ν < p.ν := by nlinarith
  obtain ⟨q, ha_q, hq_ν⟩ := exists_between hq
  have hq₁ : q < 1 := by linarith [p.ν_lt_half]
  obtain ⟨l, u, hlu, havoid, hsub⟩ :
      ∃ l u : ℝ, l < u ∧ 0 ∉ Icc l u ∧ Icc lo hi ⊆ Ioo l u := by
    by_cases hlo : 0 < lo
    · refine ⟨lo/2, hi+1, by linarith, ?_, ?_⟩
      · intro hz
        linarith [(mem_Icc.mp hz).1]
      · intro x hx
        exact ⟨by linarith [(mem_Icc.mp hx).1], by linarith [(mem_Icc.mp hx).2]⟩
    · have hhi : hi < 0 := lt_of_not_ge fun hh => h0 ⟨le_of_not_gt hlo, hh⟩
      refine ⟨lo-1, hi/2, by linarith, ?_, ?_⟩
      · intro hz
        linarith [(mem_Icc.mp hz).2]
      · intro x hx
        exact ⟨by linarith [(mem_Icc.mp hx).1], by linarith [(mem_Icc.mp hx).2]⟩
  obtain ⟨height, hh, hlocal⟩ := bulkLocal α hα₁ hα₂
  obtain ⟨rate, hrate, hlaw⟩ := hlocal p law l u q hlu.le havoid ha_q hq_ν
  have hleft := (hsub (show lo ∈ Icc lo hi from ⟨le_rfl, hK⟩)).1
  have hright := (hsub (show hi ∈ Icc lo hi from ⟨hK, le_rfl⟩)).2
  exact reduce p l u q height rate hlu hh hrate ha_q hq₁
    (fun E _ => positive_boundary_real ha hα₂ E) hlaw
    ((l+lo)/2) ((hi+u)/2) (by linarith) (by linarith)
    (by linarith) (fun x hx =>
      ⟨by linarith [(mem_Icc.mp hx).1], by linarith [(mem_Icc.mp hx).2]⟩)

/-- `alpha12` part (1), from the Gaussian isotropic estimate. -/
theorem reduceAlpha12Delocalized (bhy : IsotropicGaussianLaw)
    {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (law : EntryLaw α)
    (lo hi : ℝ) (hK : lo ≤ hi) (h0 : 0 ∉ Icc lo hi) :
    Delocalized (levySequence law) (Icc lo hi) := by
  apply withBulkReductionWindow hα₁ hα₂ law lo hi hK h0
  intro p _ _ _ _ _ hw hh hr hq hq₁ hB hLocal _ _ hl hm hu hsub
  exact delocalizedOnWindow bhy (zero_lt_one.trans hα₁) hα₂ p law hw hh hr hq hq₁ hB hLocal hl hm hu hsub

/-- `alpha12`: the bulk reduction, with the original compact interval strictly inside
an interval on the same side of zero. -/
theorem reduceAlpha12 (ext : SectionThreeInvoked)
    {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (law : EntryLaw α)
    (lo hi : ℝ) (hK : lo ≤ hi) (h0 : 0 ∉ Icc lo hi) :
    Delocalized (levySequence law) (Icc lo hi) ∧
      ∀ E ∈ Icc lo hi, FixedEnergyUniversal (levySequence law) (fun _ => density α) E := by
  apply withBulkReductionWindow hα₁ hα₂ law lo hi hK h0
  intro p _ _ _ _ _ hw hh hr hq hq₁ hB hLocal _ _ hl hm hu hsub
  exact reduceOnWindow ext (zero_lt_one.trans hα₁) hα₂ p law hw hh hr hq hq₁ hB hLocal hl hm hu hsub

/-- `alpha02`: choose the exceptional set and radius before quantifying over
the entry law, with separate inner comparison and outer local-law intervals. -/
private theorem withSmallReductionWindow (smallLocal : SmallLocal)
    (P : (α c : ℝ) → EntryLaw α → Prop)
    (reduce : ∀ (α : ℝ), α ∈ Ioo (0 : ℝ) 2 → ∀ (p : Cutoffs α) (law : EntryLaw α)
      (c l u q height rate : ℝ), l < u → 0 < height → 0 < rate → (2-α)*p.ν < q → q < 1 →
      BoundaryRegular α (Icc l u) → RemovalLocalLaw p law (Icc l u) q height rate id →
      ∀ l' u' : ℝ, l < l' → l' < u' → u' < u → Icc (-c) c ⊆ Ioo l' u' → P α c law) :
    ∃ A : Set ℝ, A ⊆ Ioo 0 2 ∧ A.Countable ∧
      (∀ α ∈ Ioo (0 : ℝ) 2, ∃ r > 0, ∀ β ∈ A, |β - α| < r → β = α) ∧
      ∀ α ∈ Ioo (0 : ℝ) 2, α ∉ A → ∃ c > 0, ∀ law : EntryLaw α, P α c law := by
  obtain ⟨A, ⟨hA, hcount, hdiscrete⟩, small⟩ := smallLocal
  refine ⟨A, hA, hcount, hdiscrete, ?_⟩
  intro α ha hnot
  let p := Classical.choice (exists_cutoffs ha.1 ha.2)
  obtain ⟨δ, hδ, hq, Cstar, hCstar, hlocal⟩ := small α ha hnot p
  obtain ⟨r, hr, hboundary⟩ := positive_boundary_near_zero ha.1 ha.2
  let w := min (1 / Cstar) r
  have hw : 0 < w := lt_min (one_div_pos.mpr hCstar) hr
  have hsub₁ : Icc (-w) w ⊆ Icc (-(1 / Cstar)) (1 / Cstar) :=
    Icc_subset_Icc (neg_le_neg (min_le_left ..)) (min_le_left ..)
  have hsub₂ : Icc (-w) w ⊆ Icc (-r) r :=
    Icc_subset_Icc (neg_le_neg (min_le_right ..)) (min_le_right ..)
  refine ⟨w/2, by positivity, fun law => ?_⟩
  have hrate := show 0 < α * δ / 8 from div_pos (mul_pos ha.1 hδ) (by norm_num)
  have hinside : Icc (-(w/2)) (w/2) ⊆ Ioo (-(3*w/4)) (3*w/4) := fun x hx =>
    ⟨by linarith [(mem_Icc.mp hx).1], by linarith [(mem_Icc.mp hx).2]⟩
  exact reduce α ha p law (w/2) (-w) w (1/2-δ) (1/Cstar) (α*δ/8)
    (by linarith) (one_div_pos.mpr hCstar) hrate hq (by linarith)
    (fun E hE => hboundary E (hsub₂ hE)) (removalLocal_restrict hsub₁ (hlocal law))
    (-(3*w/4)) (3*w/4) (by linarith) (by linarith) (by linarith) hinside

/-- `alpha02` part (1) needs only the small-energy local law and the isotropic
source estimate. The fixed-energy Gaussian flow enters part (2). -/
theorem reduceAlpha02Delocalized (bhy : IsotropicGaussianLaw) (smallLocal : SmallLocal) :
    ∃ A : Set ℝ, A ⊆ Ioo 0 2 ∧ A.Countable ∧
      (∀ α ∈ Ioo (0 : ℝ) 2, ∃ r > 0, ∀ β ∈ A, |β - α| < r → β = α) ∧
      ∀ α ∈ Ioo (0 : ℝ) 2, α ∉ A → ∃ c > 0, ∀ law : EntryLaw α,
        Delocalized (levySequence law) (Icc (-c) c) := by
  apply withSmallReductionWindow smallLocal
  intro α ha p law c l u q height rate hl hh hr hq hq₁ hB hLocal l' u' hl' hwin hu' hsub
  exact delocalizedOnWindow bhy ha.1 ha.2 p law hl hh hr hq hq₁ hB hLocal hl' hwin hu' hsub

/-- `alpha02`: choose the exceptional set and the radius before quantifying over
the fixed entry law. Shrinking the window also preserves the scalar density bounds. -/
theorem reduceAlpha02 (ext : SectionThreeInvoked) (paper : SectionThreeManuscript) :
    ∃ A : Set ℝ, A ⊆ Ioo 0 2 ∧ A.Countable ∧
      (∀ α ∈ Ioo (0 : ℝ) 2, ∃ r > 0, ∀ β ∈ A, |β - α| < r → β = α) ∧
      ∀ α ∈ Ioo (0 : ℝ) 2, α ∉ A → ∃ c > 0, ∀ law : EntryLaw α,
        Delocalized (levySequence law) (Icc (-c) c) ∧
          ∀ E ∈ Icc (-c) c, FixedEnergyUniversal (levySequence law) (fun _ => density α) E := by
  apply withSmallReductionWindow paper.smallLocal
  intro α ha p law c l u q height rate hl hh hr hq hq₁ hB hLocal l' u' hl' hwin hu' hsub
  exact reduceOnWindow ext ha.1 ha.2 p law hl hh hr hq hq₁ hB hLocal hl' hwin hu' hsub

end LevyProbe
