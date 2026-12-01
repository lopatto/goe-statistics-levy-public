module

public import Gaussian.LSYPaddedShiftPrimitiveDilation
public import Gaussian.DysonPaddedReferenceCells
public import Gaussian.ShiftPrimitiveComparison

/-! The primitive shift is a native statistic even when the padded arrays include ghosts. -/

@[expose] public section

noncomputable section

open Set
open scoped NNReal BigOperators

namespace LevyProbe

/-- A primitive increment vanishes when its two arguments lie on the
same side of the support of the smooth spatial cutoff. -/
theorem cutoffShiftPrimitive_scaled_sub_eq_zero_of_same_tail {R x y : ℝ} (hR : 0 < R)
    {p : ℝ → ℝ} (hp : Continuous p)
    (hTail : (x ≤ -(2*R) ∧ y ≤ -(2*R)) ∨ (2*R ≤ x ∧ 2*R ≤ y)) :
    cutoffShiftPrimitive (scaledShiftCutoff R) p x-cutoffShiftPrimitive (scaledShiftCutoff R) p y = 0 := by
  apply cutoffShiftPrimitive_sub_eq_zero_of_slope_eq_zero (contDiff_scaledShiftCutoff R).continuous hp
  intro u hu
  have hSize : 2*R ≤ |u| := by
    rcases hTail with hL | hU
    · have h := hu.2.trans (max_le hL.2 hL.1)
      exact (show 2*R ≤ -u by linarith only [h]).trans (neg_le_abs u)
    · exact ((le_min hU.2 hU.1).trans hu.1).trans (le_abs_self u)
  rw [scaledShiftCutoff_eq_zero hR hSize,zero_mul]

/-- Monotone arrays that are already beyond the cutoff at the two anchor
ranks contribute to the shift only on that single finite rank interval. -/
theorem sum_cutoffShiftPrimitive_scaled_sub_eq_rank_interval {n : ℕ}
    {R : ℝ} (hR : 0 < R) {p : ℝ → ℝ} (hp : Continuous p)
    {x y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y) (lo hi : Fin n)
    (hLo : x lo ≤ -(2*R) ∧ y lo ≤ -(2*R)) (hHi : 2*R ≤ x hi ∧ 2*R ≤ y hi) :
    let F := cutoffShiftPrimitive (scaledShiftCutoff R) p
    ∑ i : Fin n, (F (x i)-F (y i)) = ∑ i ∈ Finset.Icc lo hi, (F (x i)-F (y i)) := by
  intro F
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hNot
  have h : i < lo ∨ hi < i := by
    simpa only [Finset.mem_Icc,not_and_or,not_le] using hNot
  apply cutoffShiftPrimitive_scaled_sub_eq_zero_of_same_tail hR hp
  rcases h with h | h
  · exact Or.inl ⟨(hx h.le).trans hLo.1,(hy h.le).trans hLo.2⟩
  · exact Or.inr ⟨hHi.1.trans (hx h.le),hHi.2.trans (hy h.le)⟩

/-- A consecutive retained native block occupies the entire corresponding
padded rank interval, with no gaps between native indices. -/
theorem map_Icc_dysonPaddedRank {n : ℕ} (center lo hi : Fin (n+1)) :
    (Finset.Icc lo hi).map (dysonPaddedRank center).toEmbedding =
      Finset.Icc (dysonPaddedRank center lo) (dysonPaddedRank center hi) := by
  ext j
  simp only [Finset.mem_map,Finset.mem_Icc]
  constructor
  · rintro ⟨i,hi',rfl⟩
    exact ⟨(dysonPaddedRank center).monotone hi'.1,
      (dysonPaddedRank center).monotone hi'.2⟩
  · intro hj
    obtain ⟨i,rfl⟩ := mem_range_dysonPaddedRank_of_mem_Icc center hj
    exact ⟨i,⟨(dysonPaddedRank center).le_iff_le.mp hj.1,
      (dysonPaddedRank center).le_iff_le.mp hj.2⟩,rfl⟩

/-- If the observed padded samples and the classical comparison agree on
the retained central block, the full padded cutoff statistic equals the
full native cutoff statistic. The two anchor margins eliminate every
outer term, including ghosts. -/
theorem lsy_padded_full_shiftPrimitive_statistic_eq_native {n : ℕ}
    (center lo hi : Fin (n+1)) {R : ℝ} (hR : 0 < R)
    {time density cutoff : ℝ≥0} (ht : 0 < time) (hρ : 0 < density) (hc : 0 < cutoff)
    (x γ : Fin (n+1) → ℝ) (X Γ : Fin (2*n+1) → ℝ)
    (hx : Monotone x) (hγ : Monotone γ) (hX : Monotone X) (hΓ : Monotone Γ)
    (hLo : x lo ≤ -(2*R) ∧ γ lo ≤ -(2*R)) (hHi : 2*R ≤ x hi ∧ 2*R ≤ γ hi) :
    let a := dysonPaddedEnergyScale n
    let aNN : ℝ≥0 := ⟨a,(dysonPaddedEnergyScale_pos n).le⟩
    (∀ j ∈ Set.Icc lo hi, X (dysonPaddedRank center j) = a*x j ∧ Γ (dysonPaddedRank center j) = a*γ j) →
    let F := cutoffShiftPrimitive (scaledShiftCutoff (a*R))
      (truncatedCauchyLebesgueDensity (aNN*time) density (aNN*cutoff))
    let f := cutoffShiftPrimitive (scaledShiftCutoff R) (truncatedCauchyLebesgueDensity time density cutoff)
    (∑ j : Fin (2*n+1), (F (X j)-F (Γ j))) = ∑ j : Fin (n+1), (f (x j)-f (γ j)) := by
  intro a aNN hGrid F f
  have ha : 0 < a := dysonPaddedEnergyScale_pos n
  have haNN : 0 < aNN := ha
  have hp := (contDiff_truncatedCauchyLebesgueDensity ht hρ hc).continuous
  have hp' := (contDiff_truncatedCauchyLebesgueDensity (mul_pos haNN ht) hρ (mul_pos haNN hc)).continuous
  have hLH : lo ≤ hi := by
    by_contra! h
    have hBound := (hx h.le).trans hLo.1
    linarith only [hBound,hHi.1,hR]
  have hGridL := hGrid lo ⟨le_rfl,hLH⟩
  have hGridH := hGrid hi ⟨hLH,le_rfl⟩
  have hLo' : X (dysonPaddedRank center lo) ≤ -(2*(a*R)) ∧
      Γ (dysonPaddedRank center lo) ≤ -(2*(a*R)) := by
    rw [hGridL.1,hGridL.2,show -(2*(a*R))=a*(-(2*R)) by ring]
    exact ⟨mul_le_mul_of_nonneg_left hLo.1 ha.le,mul_le_mul_of_nonneg_left hLo.2 ha.le⟩
  have hHi' : 2*(a*R) ≤ X (dysonPaddedRank center hi) ∧
      2*(a*R) ≤ Γ (dysonPaddedRank center hi) := by
    rw [hGridH.1,hGridH.2,show 2*(a*R)=a*(2*R) by ring]
    exact ⟨mul_le_mul_of_nonneg_left hHi.1 ha.le,mul_le_mul_of_nonneg_left hHi.2 ha.le⟩
  have hPad := sum_cutoffShiftPrimitive_scaled_sub_eq_rank_interval (mul_pos ha hR) hp' hX hΓ
    (dysonPaddedRank center lo) (dysonPaddedRank center hi) hLo' hHi'
  have hNative := sum_cutoffShiftPrimitive_scaled_sub_eq_rank_interval hR hp hx hγ lo hi hLo hHi
  change (∑ j, (F (X j)-F (Γ j))) = ∑ j, (f (x j)-f (γ j))
  dsimp only at hPad hNative
  change (∑ j, (F (X j)-F (Γ j))) = ∑ j ∈ Finset.Icc (dysonPaddedRank center lo) (dysonPaddedRank center hi),
    (F (X j)-F (Γ j)) at hPad
  change (∑ j, (f (x j)-f (γ j))) = ∑ j ∈ Finset.Icc lo hi, (f (x j)-f (γ j)) at hNative
  rw [hPad,hNative,← map_Icc_dysonPaddedRank,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j hj
  have hv := hGrid j (Finset.mem_Icc.mp hj)
  change F (X (dysonPaddedRank center j))-F (Γ (dysonPaddedRank center j)) = f (x j)-f (γ j)
  rw [hv.1,hv.2]
  have h (u : ℝ) : F (a*u) = f u :=
    cutoffShiftPrimitive_truncatedCauchyDensity_mul_all_scales haNN ht hρ hc R u
  rw [h,h]

end LevyProbe
