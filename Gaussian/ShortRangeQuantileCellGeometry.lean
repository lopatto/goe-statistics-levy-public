module

public import Gaussian.ShortRangeQuantileCells

/-! Endpoint and separation geometry for the central quantile quadratures. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Function

namespace LevyProbe

/-- Rigidity at a cell's upper quantile plus its width bounds the displacement of the
associated sample point from every point in that cell. -/
theorem abs_sub_le_on_shortRangeQuantileCell {γ : ℤ → ℝ} {j : ℤ} {v ε w : ℝ}
    (hMove : |v-γ j| ≤ ε) (hWidth : γ j-γ (j-1) ≤ w) {x : ℝ}
    (hx : x ∈ shortRangeQuantileCell γ j) : |v-x| ≤ ε+w := by
  have h : γ j-x ≤ w := (sub_le_sub_left hx.1.le _).trans hWidth
  calc
    _ = |(v-γ j)+(γ j-x)| := by congr 1; ring
    _ ≤ |v-γ j|+|γ j-x| := abs_add_le ..
    _ ≤ _ := by rw [abs_of_nonneg (sub_nonneg.2 hx.2)]; exact add_le_add hMove h

/-- Exact central omitted cells and the single unmatched cell at the left cutoff.
The singleton boundary of the original closed short interval is null. -/
theorem ae_eq_shortRangeOmittedNear_union_boundary
    {γ : ℤ → ℝ} (hγ : Monotone γ) (μ : Measure ℝ)
    {a l r b : ℤ} (ha : a ≤ l-1) (hlr : l ≤ r) (hb : r ≤ b)
    (hNull : μ {γ l} = 0) :
    let K := Finset.Ioc a (l-1) ∪ Finset.Ioc r b
    let U := ⋃ j ∈ K, shortRangeQuantileCell γ j
    let L := Ioc (γ a) (γ b) ∩ (Icc (γ l) (γ r))ᶜ
    Disjoint U (shortRangeQuantileCell γ l) ∧
      L =ᵐ[μ] U ∪ shortRangeQuantileCell γ l := by
  intro K U L
  have hlK : l ∉ K := by
    simp only [K,Finset.mem_union,Finset.mem_Ioc,not_or]
    exact ⟨fun h => by omega,fun h => by omega⟩
  have hDisj : Disjoint U (shortRangeQuantileCell γ l) := by
    unfold U
    rw [disjoint_iUnion_left]
    intro j
    rw [disjoint_iUnion_left]
    intro hj
    exact pairwiseDisjoint_shortRangeQuantileCell hγ (fun h => hlK (h ▸ hj))
  refine ⟨hDisj,?_⟩
  have hNear : U ∪ shortRangeQuantileCell γ l = Ioc (γ a) (γ l) ∪ Ioc (γ r) (γ b) := by
    unfold U K shortRangeQuantileCell
    change (⋃ j ∈ (Finset.Ioc a (l-1) ∪ Finset.Ioc r b), shortRangeQuantileCell γ j) ∪
      Ioc (γ (l-1)) (γ l) = _
    rw [Finset.set_biUnion_union,biUnion_shortRangeQuantileCell_eq hγ,biUnion_shortRangeQuantileCell_eq hγ,
      union_right_comm,Ioc_union_Ioc_eq_Ioc (hγ ha) (hγ (by omega))]
  rw [hNear]
  have hAE : ∀ᵐ x ∂μ, x ≠ γ l := by
    rw [ae_iff]
    simpa using hNull
  filter_upwards [hAE] with x hx
  change (x ∈ Ioc (γ a) (γ b) ∩ (Icc (γ l) (γ r))ᶜ) ↔
    (x ∈ Ioc (γ a) (γ l) ∪ Ioc (γ r) (γ b))
  simp only [mem_inter_iff,mem_compl_iff,mem_Icc,not_and_or,not_le,mem_union,mem_Ioc]
  have hγa : γ a ≤ γ l := hγ (by omega)
  have hγb : γ l ≤ γ b := hγ (hlr.trans hb)
  have hγr : γ l ≤ γ r := hγ hlr
  constructor
  · rintro ⟨⟨hla,hub⟩,h | h⟩
    · exact Or.inl ⟨hla,h.le⟩
    · exact Or.inr ⟨h,hub⟩
  · rintro (⟨hla,hub⟩ | ⟨hla,hub⟩)
    · exact ⟨⟨hla,hub.trans hγb⟩,Or.inl (lt_of_le_of_ne hub hx)⟩
    · exact ⟨⟨hγa.trans_lt (hγr.trans_lt hla),hub⟩,Or.inr hla⟩

/-- Rigidity at the two buffered boundaries and at the observation point already
separates every outer empirical rank, by monotonicity of the full configuration. -/
theorem shortRange_empirical_far_gap_of_buffer {ι : Type*} [LinearOrder ι]
    {v : ι → ℝ} (hv : Monotone v) {i a b : ι}
    {ξ γa γb G e : ℝ} (ha : γa ≤ ξ-2*G) (hb : ξ+2*G ≤ γb)
    (hE : |v i-ξ| ≤ e) (hA : |v a-γa| ≤ e) (hB : |v b-γb| ≤ e) (hEps : 2*e ≤ G)
    {j : ι} (hj : j ≤ a ∨ b ≤ j) : G ≤ |v i-v j| := by
  rw [abs_le] at hE hA hB
  rcases hj with h | h
  · have hMono := hv h
    exact le_abs.2 (Or.inl (by linarith only [ha,hE.1,hA.2,hEps,hMono]))
  · have hMono := hv h
    exact le_abs.2 (Or.inr (by linarith only [hb,hE.2,hB.1,hEps,hMono]))

end LevyProbe
