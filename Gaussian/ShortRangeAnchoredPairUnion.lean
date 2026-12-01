module

public import Gaussian.ShortRangeUniformFiniteSpeed

/-! The original anchored section is a finite union over the pairs of labels. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace LevyProbe

/-- A whole-window estimate for each eligible entry costs at most the square
of the number of labels when all original labels are considered simultaneously. -/
theorem measure_shortRange_anchoredPairUnion_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (S : Set ℝ) (good : Set Ω)
    (eligible : Fin n → Fin n → Prop) (K : ℝ → Ω → Fin n → Fin n → ℝ)
    {threshold : ℝ} {ε : ℝ≥0∞}
    (hBound : ∀ i j, eligible i j →
      P (good ∩ {w | ∃ t ∈ S, threshold < K t w i j}) ≤ ε) :
    P (good ∩ {w | ∃ t ∈ S, ∃ i j, eligible i j ∧ threshold < K t w i j}) ≤
      (n:ℝ≥0∞)^2*ε := by
  classical
  let bad (p : Fin n × Fin n) := good ∩ {w | ∃ t ∈ S, eligible p.1 p.2 ∧ threshold < K t w p.1 p.2}
  have hSub : good ∩ {w | ∃ t ∈ S, ∃ i j, eligible i j ∧ threshold < K t w i j} ⊆
      ⋃ p ∈ (Finset.univ : Finset (Fin n × Fin n)), bad p := by
    rintro w ⟨hw,t,ht,i,j,he,hLarge⟩
    exact mem_iUnion₂.mpr ⟨(i,j),Finset.mem_univ _,hw,t,ht,he,hLarge⟩
  have hP (p : Fin n × Fin n) : P (bad p) ≤ ε := by
    by_cases h : eligible p.1 p.2
    · refine (measure_mono ?_).trans (hBound p.1 p.2 h)
      rintro w ⟨hw,t,ht,_,he⟩
      exact ⟨hw,t,ht,he⟩
    · have hEmpty : bad p = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro w ⟨_,t,_,he,_⟩
        exact h he
      rw [hEmpty,measure_empty]
      exact zero_le
  calc
    _ ≤ P (⋃ p ∈ (Finset.univ : Finset (Fin n × Fin n)), bad p) := measure_mono hSub
    _ ≤ ∑ p : Fin n × Fin n, P (bad p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p : Fin n × Fin n, ε := Finset.sum_le_sum fun p _ => hP p
    _ = _ := by simp [Fintype.card_prod,nsmul_eq_mul,pow_two]

end LevyProbe
