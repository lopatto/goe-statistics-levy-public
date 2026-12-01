module

public import Gaussian.ShortRangeOmittedOptimizedTail
public import Gaussian.ShortRangeQuantileCellGeometry

/-! The central matching data for the actual interval of omitted ranks. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Function

namespace LevyProbe

private theorem biUnion_ranked_quantileCells {ι : Type*} (rank : ι ↪ ℤ) (K : Finset ι)
    (γ : ℤ → ℝ) :
    (⋃ j ∈ K, shortRangeQuantileCell γ (rank j)) =
      (⋃ k ∈ K.map rank, shortRangeQuantileCell γ k) := by
  rw [Finset.map_eq_image,Finset.set_biUnion_finset_image]

/-- A complement of a spatial interval stays a fixed distance from its interior
observation center as soon as each of the two endpoints does. -/
theorem shortRange_gap_outside_referenceInterval {E a b L : ℝ}
    (ha : a ≤ E-L) (hb : E+L ≤ b) {x : ℝ} (hx : x ∉ Icc a b) :
    L ≤ |E-x| := by
  simp only [mem_Icc,not_and_or,not_le] at hx
  rcases hx with h | h
  · exact (show L ≤ E-x by linarith only [ha,h]).trans (le_abs_self _)
  · exact (show L ≤ -(E-x) by linarith only [hb,h]).trans (neg_le_abs _)

/-- The main and omitted central matches are obtained from the same consecutive
rank cells. The retained interval excludes one left endpoint cell of the quadrature,
so it is included as the explicit inner remainder. The whole central match has no
remainder. -/
theorem exists_shortRangeMatchedCells_of_rank_interval {ι : Type*} [DecidableEq ι]
    (rank : ι ↪ ℤ) (K Q : Finset ι) (v : ι → ℝ)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    {γ : ℤ → ℝ} (hγ : Monotone γ) {a l r b : ℤ}
    (ha : a ≤ l-1) (hlr : l ≤ r) (hb : r ≤ b) (hNull : μ {γ l} = 0)
    (hQ : Q.map rank = Finset.Ioc a b)
    (hK : (K ∩ Q).map rank = Finset.Ioc a (l-1) ∪ Finset.Ioc r b)
    {N p ε w e E L G : ℝ}
    (hCDF : ∀ j ∈ Icc a b, μ.real (Iic (γ j)) = p+(j:ℝ)/N)
    (hRigidity : ∀ j ∈ Q, |v j-γ (rank j)| ≤ ε)
    (hWidth : ∀ j ∈ Q, γ (rank j)-γ (rank j-1) ≤ w)
    (hCloseBudget : ε+w ≤ e) (hLeft : γ l ≤ E-L) (hRight : E+L ≤ γ r) :
    let U := Ioc (γ a) (γ b)
    let S := (Icc (γ l) (γ r))ᶜ
    ∃ (M₁ : ShortRangeMatchedCells μ v (K ∩ Q) (S ∩ U) N⁻¹ e E L)
      (M₅ : ShortRangeMatchedCells μ v Q U N⁻¹ e E G),
      M₁.remainder = shortRangeQuantileCell γ l ∧ μ.real M₁.remainder = N⁻¹ ∧
      μ.real M₅.remainder = 0 ∧
      ∀ j ∈ K ∩ Q, ∀ x ∈ M₁.cell j, L ≤ |E-x| := by
  intro U S
  let A (j : ι) := shortRangeQuantileCell γ (rank j)
  have hA (j : ι) : MeasurableSet (A j) := measurableSet_shortRangeQuantileCell γ (rank j)
  have hd : Pairwise (Disjoint on A) :=
    fun i j h => pairwiseDisjoint_shortRangeQuantileCell hγ (fun e => h (rank.injective e))
  have hRank (j : ι) (hj : j ∈ Q) : rank j ∈ Finset.Ioc a b := by
    rw [← hQ]
    exact Finset.mem_map.2 ⟨j,hj,rfl⟩
  have hMass (j : ι) (hj : j ∈ Q) : μ.real (A j) = N⁻¹ := by
    have h := Finset.mem_Ioc.1 (hRank j hj)
    exact measureReal_shortRangeQuantileCell hγ μ (rank j)
      (hCDF _ ⟨by omega,by omega⟩) (hCDF _ ⟨h.1.le,h.2⟩)
  have hClose (j : ι) (hj : j ∈ Q) (x : ℝ) (hx : x ∈ A j) : |v j-x| ≤ e :=
    (abs_sub_le_on_shortRangeQuantileCell (hRigidity j hj) (hWidth j hj) hx).trans hCloseBudget
  have hU : (⋃ j ∈ Q, A j) = U := by
    rw [biUnion_ranked_quantileCells rank Q γ,hQ,biUnion_shortRangeQuantileCell_eq hγ]
  have hU₁ : (⋃ j ∈ K ∩ Q, A j) =
      (⋃ j ∈ Finset.Ioc a (l-1) ∪ Finset.Ioc r b, shortRangeQuantileCell γ j) := by
    rw [biUnion_ranked_quantileCells rank (K ∩ Q) γ,hK]
  obtain ⟨hd₁,hCover₁⟩ := ae_eq_shortRangeOmittedNear_union_boundary hγ μ ha hlr hb hNull
  rw [← hU₁] at hd₁ hCover₁
  have hB (x : ℝ) (hx : x ∈ shortRangeQuantileCell γ l) : L ≤ |E-x| :=
    (show L ≤ E-x by linarith only [hx.2,hLeft]).trans (le_abs_self _)
  let M₁ : ShortRangeMatchedCells μ v (K ∩ Q) (S ∩ U) N⁻¹ e E L := {
    cell := A
    remainder := shortRangeQuantileCell γ l
    measurable_cell := fun j _ => hA j
    disjoint_cells := hd.set_pairwise _
    mass_cell := fun j hj => hMass j (Finset.mem_inter.1 hj).2
    point_close := fun j hj => hClose j (Finset.mem_inter.1 hj).2
    measurable_remainder := measurableSet_shortRangeQuantileCell γ l
    disjoint_remainder := hd₁
    cover := by rw [inter_comm]; exact hCover₁
    remainder_far := hB }
  let M₅ : ShortRangeMatchedCells μ v Q U N⁻¹ e E G := {
    cell := A
    remainder := ∅
    measurable_cell := fun j _ => hA j
    disjoint_cells := hd.set_pairwise _
    mass_cell := hMass
    point_close := hClose
    measurable_remainder := MeasurableSet.empty
    disjoint_remainder := disjoint_empty _
    cover := by rw [union_empty,hU]
    remainder_far := by simp }
  have hMB : μ.real (shortRangeQuantileCell γ l) = N⁻¹ :=
    measureReal_shortRangeQuantileCell hγ μ l (hCDF _ ⟨ha,by omega⟩) (hCDF _ ⟨by omega,by omega⟩)
  refine ⟨M₁,M₅,rfl,hMB,measureReal_empty,?_⟩
  intro j hj x hx
  have hRank : rank j ∈ (K ∩ Q).map rank := Finset.mem_map.2 ⟨j,hj,rfl⟩
  rw [hK] at hRank
  rcases Finset.mem_union.1 hRank with h | h
  · have hℓ : rank j ≤ l := (Finset.mem_Ioc.1 h).2.trans (by omega)
    have hBound : x ≤ γ l := hx.2.trans (hγ hℓ)
    exact (show L ≤ E-x by linarith only [hBound,hLeft]).trans (le_abs_self _)
  · have hℓ : r ≤ rank j-1 := by have h := (Finset.mem_Ioc.1 h).1; omega
    have hBound : γ r ≤ x := (hγ hℓ).trans hx.1.le
    exact (show L ≤ -(E-x) by linarith only [hBound,hRight]).trans (neg_le_abs _)

end LevyProbe
