module

public import Gaussian.ShortRangeKernelPrefix
public import Mathlib.Topology.Bases

/-! Measurability of uniform comparisons on the ordered time window. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory TopologicalSpace
open scoped BigOperators

namespace LevyProbe

/-- Uniform weak inequalities between continuous sample functions can be
checked on a countable dense set. -/
theorem measurableSet_forall_le_of_measurable_continuous {Ω T : Type*} [MeasurableSpace Ω]
    [TopologicalSpace T] [SeparableSpace T] (X Y : Ω → T → ℝ)
    (hX : ∀ t, Measurable (fun ω => X ω t)) (hY : ∀ t, Measurable (fun ω => Y ω t))
    (hXC : ∀ ω, Continuous (X ω)) (hYC : ∀ ω, Continuous (Y ω)) :
    MeasurableSet {ω | ∀ t, X ω t ≤ Y ω t} := by
  obtain ⟨D,hCount,hDense⟩ := exists_countable_dense T
  let _ : Countable D := hCount.to_subtype
  have hSet : {ω | ∀ t, X ω t ≤ Y ω t} = ⋂ t : D, {ω | X ω t ≤ Y ω t} := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun H t => H t, fun H t => ?_⟩
    have hClosed : IsClosed {u | X ω u ≤ Y ω u} := isClosed_le (hXC ω) (hYC ω)
    have hSub : D ⊆ {u | X ω u ≤ Y ω u} := fun u hu => H ⟨u,hu⟩
    exact (closure_minimal hSub hClosed) (hDense t)
  rw [hSet]
  exact MeasurableSet.iInter fun t => measurableSet_le (hX t) (hY t)

/-- `universalityperturbation2`: the measurable kernel entry retains
both time variables' joint continuity at any fixed particle path. -/
theorem continuousOn_shortRangeMeasurableParticleKernel_times {n : ℕ} {a b : ℝ}
    (left right radius : ℕ) {scale : ℝ} (hScale : 0 ≤ scale)
    (x : ShortRangeParticlePath n a b) (i j : Fin n) :
    ContinuousOn (fun p : ℝ×ℝ => shortRangeMeasurableParticleKernel left right radius scale i j (x,p))
      (shortRangeTimeTriangle a b) := by
  let A := shortRangeParticleRatePath left right radius scale x
  have hA : A ∈ shortRangeRatePathAdmissible (Fin n) a b :=
    shortRangeParticleRatePath_mem_admissible left right radius hScale x
  let F (p : ℝ×ℝ) : ShortRangeRatePath (Fin n) a b × (ℝ×ℝ) := (A,p)
  have hF : Continuous F := continuous_const.prodMk continuous_id
  have h := (continuousOn_shortRangeRatePathKernel i j).comp hF.continuousOn
    (fun p hp => show F p ∈ shortRangeRatePathAdmissible (Fin n) a b ×ˢ shortRangeTimeTriangle a b from ⟨hA,hp⟩)
  exact h.congr fun p hp => shortRangeMeasurableParticleKernel_apply left right radius hScale x hp i j

/-- `universalityperturbation2`: the uniform cutoff-kernel bounds used
as probabilistic events may be imposed on any subset of ordered times
and any finite collection of edges. -/
theorem measurableSet_shortRangeParticleKernel_uniform_le {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {a b : ℝ} (left right radius : ℕ) {scale : ℝ} (hScale : 0 ≤ scale)
    (path : Ω → ShortRangeParticlePath n a b) (hPath : Measurable path)
    (window : Set (ℝ×ℝ)) (hWindow : window ⊆ shortRangeTimeTriangle a b)
    (edges : Finset (Fin n × Fin n)) (bound : ℝ×ℝ → ℝ) (hBound : ContinuousOn bound window) :
    MeasurableSet {ω | ∀ p ∈ window, ∀ edge ∈ edges,
      shortRangeMeasurableParticleKernel left right radius scale edge.1 edge.2 (path ω,p) ≤ bound p} := by
  let good (edge : Fin n × Fin n) : Set Ω := {ω | ∀ p : window,
    shortRangeMeasurableParticleKernel left right radius scale edge.1 edge.2 (path ω,p.val) ≤ bound p.val}
  have hGood (edge : Fin n × Fin n) : MeasurableSet (good edge) := by
    refine measurableSet_forall_le_of_measurable_continuous _ _ (fun p => ?_) (fun _ => measurable_const)
      (fun ω => ?_) (fun _ => hBound.domRestrict)
    · exact (measurable_shortRangeMeasurableParticleKernel left right radius scale edge.1 edge.2).comp
        (hPath.prodMk measurable_const)
    · exact ((continuousOn_shortRangeMeasurableParticleKernel_times left right radius hScale (path ω)
        edge.1 edge.2).mono hWindow).domRestrict
  have hSet : {ω | ∀ p ∈ window, ∀ edge ∈ edges,
      shortRangeMeasurableParticleKernel left right radius scale edge.1 edge.2 (path ω,p) ≤ bound p} =
      ⋂ edge : (↥edges), good edge.val := by
    ext ω
    simp only [good,mem_iInter,mem_ofPred_eq]
    exact ⟨fun H e p => H p.val p.property e.val e.property,
      fun H p hp e he => H ⟨e,he⟩ ⟨p,hp⟩⟩
  rw [hSet]
  exact MeasurableSet.iInter fun e => hGood e.val

/-- The weighted column required for the stopped finite-speed argument
is measurable at fixed times when the weights are measurable. -/
theorem measurable_shortRangeWeightedParticleKernelColumn {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {a b : ℝ} (left right radius : ℕ) (scale s t : ℝ) (source : Fin n)
    (path : Ω → ShortRangeParticlePath n a b) (hPath : Measurable path)
    (weight : Ω → Fin n → ℝ) (hWeight : ∀ i, Measurable (fun ω => weight ω i)) :
    Measurable (fun ω => ∑ i, weight ω i *
      shortRangeMeasurableParticleKernel left right radius scale i source (path ω,(s,t))) := by
  refine Finset.measurable_sum _ fun i _ => (hWeight i).mul ?_
  exact (measurable_shortRangeMeasurableParticleKernel left right radius scale i source).comp
    (hPath.prodMk measurable_const)

/-- A weighted column agrees for two collision-free trajectories that
agree on the start-to-observation window. -/
theorem shortRangeWeightedParticleKernelColumn_eq_of_prefix {n : ℕ} {a c b : ℝ} (hcb : c ≤ b)
    (left right radius : ℕ) {scale : ℝ} (hScale : 0 ≤ scale)
    (x : ShortRangeParticlePath n a b) (y : ShortRangeParticlePath n a c)
    (hx : x ∈ shortRangeDistinctParticlePaths n a b) (hy : y ∈ shortRangeDistinctParticlePaths n a c)
    {s t : ℝ} (hs : s ∈ Icc a c) (ht : t ∈ Icc s c)
    (hSame : ∀ u (hu : u ∈ Icc s t),
      x ⟨u,Icc_subset_Icc hs.1 (ht.2.trans hcb) hu⟩ = y ⟨u,Icc_subset_Icc hs.1 ht.2 hu⟩)
    (source : Fin n) (weight : Fin n → ℝ) :
    (∑ i, weight i * shortRangeMeasurableParticleKernel left right radius scale i source (x,(s,t))) =
      ∑ i, weight i * shortRangeMeasurableParticleKernel left right radius scale i source (y,(s,t)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shortRangeMeasurableParticleKernel_eq_of_prefix hcb left right radius hScale x y hx hy hs ht hSame i source]

end LevyProbe
