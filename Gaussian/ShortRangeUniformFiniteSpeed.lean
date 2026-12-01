module

public import Gaussian.ShortRangeAnchoredTailSemigroup
public import Gaussian.ShortRangeKernelPrefix
public import Gaussian.ShortRangeComparisonStartGrid

/-! A finite union over deterministic anchor times yields all short two-time bounds. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace LevyProbe

/-- The correctly directed earlier grid point covers any pair of nearby dates. The
probability bound charges only the original regularity event and the finitely many
anchored section estimates, even with no time discretization of the two-time target. -/
theorem measure_shortRangeKernel_twoTimeTail_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} {T width : ℝ}
    (grid : Finset ℝ) (hGrid : ↑grid ⊆ Icc (0:ℝ) T)
    (hCover : ∀ s ∈ Icc (0:ℝ) T, ∃ q ∈ grid, q ≤ s ∧ s-q ≤ width)
    (rate : Ω → ℝ → Fin n → Fin n → ℝ) (U : Ω → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (good : Set Ω) {ε₀ ε : ℝ≥0∞} (hGoodProb : P goodᶜ ≤ ε₀)
    (hKernel : ∀ w ∈ good, ShortRangeKernelOn (rate w) 0 T (U w))
    (hSym : ∀ w ∈ good, ∀ s ∈ Icc (0:ℝ) T, ∀ i j, rate w s i j = rate w s j i)
    (hRate : ∀ w ∈ good, ∀ s ∈ Icc (0:ℝ) T, ∀ i j, 0 ≤ rate w s i j)
    (center core bridge middle outer speed : ℕ)
    (hCore : core+speed ≤ bridge) (hBridge : bridge+speed ≤ middle) (hOuter : middle+speed ≤ outer)
    {p : ℝ} (hp : p < (n:ℝ)⁻¹) :
    let d (i : Fin n) := Nat.dist i.val center
    let opposite (i j : Fin n) :=
      (i.val ≤ center ∧ center ≤ j.val) ∨ (j.val ≤ center ∧ center ≤ i.val)
    let anchored (i j : Fin n) :=
      (d j ≤ outer ∧ speed < Nat.dist j.val i.val) ∨
        (outer < d j ∧ (d i ≤ middle ∨ opposite j i))
    let target (i j : Fin n) :=
      (d j ≤ middle ∧ 2*speed < Nat.dist j.val i.val) ∨
        (middle < d j ∧ (d i ≤ core ∨ opposite j i))
    (∀ q ∈ grid, P (good ∩ {w | ∃ u ∈ Icc q (min (q+2*width) T), ∃ i j,
      anchored i j ∧ p < U w q u i j}) ≤ ε) →
    P {w | ∃ s ∈ Icc (0:ℝ) T, ∃ t ∈ Icc s T, t-s ≤ width ∧
      ∃ i j, target i j ∧ (n:ℝ)*p < U w s t i j} ≤ ε₀+(grid.card:ℝ≥0∞)*ε := by
  intro d opposite anchored target hSection
  let bad (q : ℝ) := good ∩ {w | ∃ u ∈ Icc q (min (q+2*width) T), ∃ i j,
    anchored i j ∧ p < U w q u i j}
  have hSub : {w | ∃ s ∈ Icc (0:ℝ) T, ∃ t ∈ Icc s T, t-s ≤ width ∧
      ∃ i j, target i j ∧ (n:ℝ)*p < U w s t i j} ⊆ goodᶜ ∪ ⋃ q ∈ grid, bad q := by
    rintro w ⟨s,hs,t,ht,hTime,i,j,hCase,hFail⟩
    by_cases hw : w ∈ good
    · obtain ⟨q,hq,hqs,hWidth⟩ := hCover s hs
      have hqT : q ∈ Icc (0:ℝ) T := hGrid hq
      let last := min (q+2*width) T
      have htLast : t ≤ last := le_min (by linarith only [hTime,hWidth]) ht.2
      have hsLast : s ≤ last := ht.1.trans htLast
      have hqLast : q ≤ last := hqs.trans hsLast
      apply mem_union_right
      refine mem_iUnion₂.mpr ⟨q,hq,hw,?_⟩
      by_contra hNot
      have hAnch (u : ℝ) (hu : u ∈ Icc q last) (a b : Fin n) (hab : anchored a b) :
          U w q u a b ≤ p :=
        le_of_not_gt (fun h => hNot ⟨u,hu,a,b,hab,h⟩)
      have hLast : last ≤ T := min_le_right _ _
      have hK := (hKernel w hw).restrict_end hLast
      have hTwo := hK.entry_le_of_centered_anchor_tails
        (fun u hu => hSym w hw u (Icc_subset_Icc_right hLast hu))
        (fun u hu => hRate w hw u (Icc_subset_Icc_right hLast hu))
        ⟨hqT.1,hqLast⟩ ⟨hqs,hsLast⟩ ⟨ht.1,htLast⟩ j i center core bridge middle outer speed
        hCore hBridge hOuter hp hAnch hCase
      exact hFail.not_ge hTwo
    · exact mem_union_left _ hw
  have hSum : P (⋃ q ∈ grid, bad q) ≤ (grid.card:ℝ≥0∞)*ε := calc
    _ ≤ ∑ q ∈ grid, P (bad q) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ grid, ε := Finset.sum_le_sum hSection
    _ = _ := by simp [nsmul_eq_mul]
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add hGoodProb hSum))

end LevyProbe
