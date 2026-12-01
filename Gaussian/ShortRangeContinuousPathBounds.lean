module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Bases

/-! Measurable exhaustion by finite bounds for continuous coordinate paths. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set TopologicalSpace MeasureTheory
open scoped BigOperators

namespace LevyProbe

variable {Ω ι : Type*} [Fintype ι]

/-- Joint coordinate bounds on all times of a compact interval. -/
def shortRangeContinuousPathBounds (good : Set Ω) (a b : ℝ)
    (f : ℝ → Ω → ι → ℝ) (bound : ℝ) : Set Ω :=
  good ∩ {ω | ∀ t ∈ Icc a b, ∀ i, |f t ω i| ≤ bound}

/-- Measurability is required only for the fixed-time sections; pathwise
continuity on the good event reduces the test to a countable dense set. -/
theorem measurableSet_shortRangeContinuousPathBounds [MeasurableSpace Ω] {a b bound : ℝ} (hab : a ≤ b)
    (good : Set Ω) (hGood : MeasurableSet good) (f : ℝ → Ω → ι → ℝ)
    (hMeas : ∀ t i, Measurable fun ω => f t ω i)
    (hCont : ∀ ω ∈ good, ∀ i, ContinuousOn (fun t => f t ω i) (Icc a b)) :
    MeasurableSet (shortRangeContinuousPathBounds good a b f bound) := by
  let _ : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab⟩⟩
  let point := denseSeq (Icc a b)
  have hDense : DenseRange point := denseRange_denseSeq (Icc a b)
  have hEq : shortRangeContinuousPathBounds good a b f bound =
      good ∩ ⋂ k : ℕ, ⋂ i : ι, {ω | |f (point k) ω i| ≤ bound} := by
    ext ω
    constructor
    · rintro ⟨hω,hB⟩
      exact ⟨hω,mem_iInter.mpr fun k => mem_iInter.mpr fun i => hB (point k).val (point k).property i⟩
    · rintro ⟨hω,hB⟩
      refine ⟨hω,?_⟩
      intro t ht i
      have hClosed : IsClosed {u : Icc a b | |f u ω i| ≤ bound} :=
        isClosed_le ((hCont ω hω i).domRestrict.abs) continuous_const
      have hRange : range point ⊆ {u : Icc a b | |f u ω i| ≤ bound} := by
        rintro _ ⟨k,rfl⟩
        exact mem_iInter.mp (mem_iInter.mp hB k) i
      exact (closure_minimal hRange hClosed) (hDense ⟨t,ht⟩)
  rw [hEq]
  exact hGood.inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun i =>
    measurableSet_le (continuous_abs.measurable.comp (hMeas (point k) i)) measurable_const)

/-- Continuous coordinates are bounded path by path on a compact interval,
so their measurable fixed-bound events exhaust the full good event. -/
theorem iUnion_shortRangeContinuousPathBounds {a b : ℝ} (good : Set Ω)
    (f : ℝ → Ω → ι → ℝ) (hCont : ∀ ω ∈ good, ∀ i, ContinuousOn (fun t => f t ω i) (Icc a b)) :
    (⋃ k : ℕ, shortRangeContinuousPathBounds good a b f ((k:ℝ)+1)) = good := by
  classical
  apply Subset.antisymm
  · intro ω hω
    obtain ⟨k,hk⟩ := mem_iUnion.mp hω
    exact hk.1
  · intro ω hω
    have hBound (i : ι) : ∃ C, ∀ t ∈ Icc a b, |f t ω i| ≤ C := by
      simpa only [Real.norm_eq_abs] using isCompact_Icc.exists_bound_of_continuousOn (hCont ω hω i)
    choose C hC using hBound
    obtain ⟨k,hk⟩ := exists_nat_ge (∑ i, |C i|)
    refine mem_iUnion.mpr ⟨k,hω,?_⟩
    intro t ht i
    refine (hC i t ht).trans ((le_abs_self (C i)).trans ?_)
    exact (Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (hk.trans (le_add_of_nonneg_right zero_le_one))

end LevyProbe
