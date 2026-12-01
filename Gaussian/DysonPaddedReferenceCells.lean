module

public import Gaussian.DysonPaddedJoinedWindow
public import Gaussian.InterpolationReferencePartition

/-! Exact central label and exterior atom accounting in the padded reference law. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- The shift between native and padded labels preserves the restricted
Lebesgue measure on the central continuous label segment. -/
theorem map_volume_restrict_Ico_of_label_shift (a b c : ℝ) :
    ((volume : Measure ℝ).restrict (Ico (a+c) (b+c))).map (fun u => u-c) =
      (volume : Measure ℝ).restrict (Ico a b) := by
  let F (u : ℝ) := u-c
  have hF : Measurable F := measurable_id.sub_const c
  have hVolume : (volume : Measure ℝ).map F = volume := by
    simpa only [F,sub_eq_add_neg] using map_add_right_eq_self (volume : Measure ℝ) (-c)
  have hInterval : F ⁻¹' Ico a b = Ico (a+c) (b+c) := by
    ext u
    change a ≤ u-c ∧ u-c < b ↔ a+c ≤ u ∧ u < b+c
    exact and_congr le_sub_iff_add_le sub_lt_iff_lt_add
  ext A hA
  rw [Measure.map_apply hF hA,Measure.restrict_apply (hF hA),Measure.restrict_apply hA,← hInterval,
    ← preimage_inter,← Measure.map_apply hF (hA.inter measurableSet_Ico),hVolume]

/-- Every padded rank inside the image central label interval comes from
a native rank. -/
theorem mem_range_dysonPaddedRank_of_mem_Icc {n : ℕ} (center : Fin (n+1))
    {lo hi : Fin (n+1)} {j : Fin (2*n+1)}
    (hj : j ∈ Icc (dysonPaddedRank center lo) (dysonPaddedRank center hi)) :
    j ∈ range (dysonPaddedRank center) := by
  apply (mem_range_dysonPaddedRank_iff center j).2
  have hL : (dysonPaddedRank center lo).val ≤ j.val := hj.1
  have hR : j.val ≤ (dysonPaddedRank center hi).val := hj.2
  rw [dysonPaddedRank_val] at hL hR
  have hh := hi.isLt
  omega

/-- The exterior atoms of the common enlarged reference consist exactly of
the native exterior atoms and all distant ghosts. -/
theorem sum_dysonPadded_exterior_dirac_eq {n : ℕ} (center lo hi : Fin (n+1))
    (X : Fin (2*n+1) → ℝ) :
    (∑ j ∈ (Finset.Icc (dysonPaddedRank center lo) (dysonPaddedRank center hi))ᶜ,
      Measure.dirac (X j)) =
      (∑ i ∈ (Finset.Icc lo hi)ᶜ, Measure.dirac (X (dysonPaddedRank center i)))+
        ∑ k : Fin n, Measure.dirac (X (dysonPaddedGhostRank center k)) := by
  classical
  let J := Finset.Icc (dysonPaddedRank center lo) (dysonPaddedRank center hi)
  let K := Finset.Icc lo hi
  let E (j : Fin (2*n+1)) : Measure ℝ := if j ∉ J then Measure.dirac (X j) else 0
  have hE : (∑ j ∈ Jᶜ,Measure.dirac (X j)) = ∑ j, E j := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  have hK : (∑ j : Fin (n+1), E (dysonPaddedRank center j)) =
      ∑ j ∈ Kᶜ, Measure.dirac (X (dysonPaddedRank center j)) := by
    have hMem (j : Fin (n+1)) : dysonPaddedRank center j ∈ J ↔ j ∈ K := by
      simp only [J,K,Finset.mem_Icc,(dysonPaddedRank center).le_iff_le]
    simp_rw [E,hMem,← Finset.sum_filter]
    congr 1
    ext j
    simp [K]
  have hGhost (k : Fin n) : E (dysonPaddedGhostRank center k) = Measure.dirac (X (dysonPaddedGhostRank center k)) := by
    have hNot : dysonPaddedGhostRank center k ∉ J := by
      intro hk
      have hR := mem_range_dysonPaddedRank_of_mem_Icc center (by simpa [J] using hk)
      have hQ : dysonPaddedGhostRank center k ∈ range (dysonPaddedGhostRank center) := ⟨k,rfl⟩
      rw [range_dysonPaddedGhostRank] at hQ
      obtain ⟨i,hi'⟩ := hR
      exact hQ ((mem_dysonPaddedNativeRanks center _).2 ⟨i,hi'⟩)
    change (if dysonPaddedGhostRank center k ∉ J then _ else 0) = _
    rw [ite_eq_left hNot]
  change (∑ j ∈ Jᶜ, _) = (∑ i ∈ Kᶜ, _)+_
  rw [hE,← (dysonPaddedRankEquiv center).sum_comp E,Fintype.sum_sum_type]
  simp only [dysonPaddedRankEquiv_native,dysonPaddedRankEquiv_ghost,hK,hGhost]

end LevyProbe
