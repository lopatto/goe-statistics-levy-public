module

public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-! Passing a maximal estimate from deterministic meshes to continuous paths. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory TopologicalSpace
open scoped BigOperators ENNReal Topology

namespace LevyProbe

/-- `universalityperturbation2`: a uniform maximal tail bound on the
meshes passes to continuous paths when the sampled remainder converges
in probability at each fixed observation time. Uniform convergence of
the random mesh errors is unnecessary. -/
theorem measure_good_exists_gt_le_of_grid_approx
    {Ω T : Type*} [MeasurableSpace Ω] [TopologicalSpace T] [SeparableSpace T] [Nonempty T]
    (μ : Measure Ω) (good : Set Ω) (limit : Ω → T → ℝ) (approx : ℕ → Ω → T → ℝ)
    {threshold : ℝ} {bound : ℝ≥0∞} (hCont : ∀ ω ∈ good, Continuous (limit ω))
    (hApprox : ∀ t, Tendsto (fun m => μ (good ∩ {ω | threshold/2 < |limit ω t-approx m ω t|}))
      atTop (𝓝 0))
    (hGrid : ∀ᶠ m in atTop, μ (good ∩ {ω | ∃ t, threshold/2 ≤ |approx m ω t|}) ≤ bound) :
    μ (good ∩ {ω | ∃ t, threshold < |limit ω t|}) ≤ bound := by
  let point := denseSeq T
  let finite (k : ℕ) : Set Ω := good ∩ {ω | ∃ j < k, threshold < |limit ω (point j)|}
  let grid (m : ℕ) : Set Ω := good ∩ {ω | ∃ t, threshold/2 ≤ |approx m ω t|}
  let error (m j : ℕ) : Set Ω := good ∩ {ω | threshold/2 < |limit ω (point j)-approx m ω (point j)|}
  have hFinite (k : ℕ) : μ (finite k) ≤ bound := by
    have hSum : Tendsto (fun m => ∑ j ∈ Finset.range k, μ (error m j)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range k) (fun j _ => hApprox (point j))
    have hLimit : Tendsto (fun m => bound + ∑ j ∈ Finset.range k, μ (error m j)) atTop (𝓝 bound) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := bound)).add hSum
    apply le_of_tendsto_of_tendsto (f := fun _ : ℕ => μ (finite k)) tendsto_const_nhds hLimit
    filter_upwards [hGrid] with m hm
    have hSubset : finite k ⊆ grid m ∪ (⋃ j ∈ Finset.range k, error m j) := by
      rintro ω ⟨hω,j,hj,hLarge⟩
      by_cases he : threshold/2 < |limit ω (point j)-approx m ω (point j)|
      · exact Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,hω,he⟩)
      · apply Or.inl
        refine ⟨hω,point j,?_⟩
        have hTri : |limit ω (point j)| ≤ |limit ω (point j)-approx m ω (point j)| + |approx m ω (point j)| := by
          simpa only [sub_zero] using abs_sub_le (limit ω (point j)) (approx m ω (point j)) 0
        linarith only [hLarge,hTri,le_of_not_gt he]
    exact ((measure_mono hSubset).trans (measure_union_le _ _)).trans
      (add_le_add hm (measure_biUnion_finset_le _ _))
  have hMono : Monotone finite := by
    intro k l hkl ω hω
    obtain ⟨hG,j,hj,h⟩ := hω
    exact ⟨hG,j,hj.trans_le hkl,h⟩
  have hDense : DenseRange point := denseRange_denseSeq T
  have hSubset : good ∩ {ω | ∃ t, threshold < |limit ω t|} ⊆ ⋃ k, finite k := by
    rintro ω ⟨hω,t,ht⟩
    by_contra hNot
    have hAll (j : ℕ) : |limit ω (point j)| ≤ threshold := by
      apply le_of_not_gt
      intro h
      exact hNot (mem_iUnion.mpr ⟨j+1,hω,j,Nat.lt_succ_self j,h⟩)
    have hClosed : IsClosed {u : T | |limit ω u| ≤ threshold} :=
      isClosed_le (hCont ω hω).abs continuous_const
    have hr : range point ⊆ {u : T | |limit ω u| ≤ threshold} := by
      rintro _ ⟨j,rfl⟩
      exact hAll j
    exact (not_le_of_gt ht) ((closure_minimal hr hClosed) (hDense t))
  exact (measure_mono hSubset).trans (by rw [hMono.measure_iUnion]; exact iSup_le hFinite)

end LevyProbe
