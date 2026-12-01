module

public import Gaussian.LSYNativeClassicalPair
public import Gaussian.LSYPaddedShiftPrimitiveLocalization
public import Gaussian.LSYPaddedShiftAnchorMargin
public import Gaussian.DysonPaddedTraceTrack
public import Gaussian.DysonPaddedMatrixStarts

/-! On the actual common carrier the initial padded shifts are the native linear statistics. -/

@[expose] public section

noncomputable section

open Set
open scoped NNReal BigOperators

namespace LevyProbe

/-- The actual normalized paired start leaves each retained zero-centered
native coordinate unchanged except for the exact energy compression. -/
theorem DysonPaddedPairWindow.normalizedStartPair_zero_apply_retained {n : ℕ}
    (center : Bool → Fin (n+1)) (outer gap : ℝ) (b : Bool)
    (sample : (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n) (j : Fin (n+1)) :
    normalizedStartPair (center:=center) (outer:=outer) (gap:=gap) (d:=dysonPaddedMatrixStarts)
      (fun _ => 0) b sample (dysonPaddedRank (center b) j) =
      dysonPaddedEnergyScale n*dysonPaddedMatrixStarts b sample.1 j := by
  simp only [normalizedStartPair,dysonPaddedCenteredInput,dysonPaddedStart_native,sub_zero]

/-- The full cutoff-primitive shift at each actual padded start is the
native statistic on its original initial matrix. The same selected chart
and both cutoff margins give the equality without conditioning the law. -/
theorem lsy_padded_native_shift_identity_of_chart {n : ℕ}
    (u : UpperEntries (n+1)) {s G : ℝ} (hs : 0 < s) (hG : G ≤ 1)
    (center : Bool → Fin (n+1)) (outer gap : ℝ) {lo hi : Fin (2*n+1)} (hLH : lo ≤ hi)
    {X Y : ℝ → ℝ} (hProvenance : LSYPaddedNativeChartProvenance u s G center lo hi X Y)
    (sample : (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n)
    {R E H : ℝ} (hR : 0 < R) (hE : 0 ≤ E)
    {time density cutoff : ℝ≥0} (ht : 0 < time) (hρ : 0 < density) (hc : 0 < cutoff) :
    let κ := dysonPaddedEnergyScale n
    let κNN : ℝ≥0 := ⟨κ,(dysonPaddedEnergyScale_pos n).le⟩
    let pure (b : Bool) := if b then X else Y
    let start := DysonPaddedPairWindow.normalizedStartPair
      (center:=center) (outer:=outer) (gap:=gap) (d:=dysonPaddedMatrixStarts) (fun _ => 0)
    let reference (b : Bool) (j : Fin (2*n+1)) := pure b (projIcc lo hi hLH j).val
    let γ (b : Bool) (i : Fin (n+1)) :=
      if b then freeClassicalLocation u s i else lsyGOEClassicalLocation i
    let F := cutoffShiftPrimitive (scaledShiftCutoff (κ*R))
      (truncatedCauchyLebesgueDensity (κNN*time) density (κNN*cutoff))
    let f := cutoffShiftPrimitive (scaledShiftCutoff R) (truncatedCauchyLebesgueDensity time density cutoff)
    2*(κ*R)+E ≤ H →
    (∀ b, pure b lo ≤ -H ∧ H ≤ pure b hi) →
    (∀ b, Monotone (start b sample)) →
    (∀ b j, j ∈ Icc lo hi → |start b sample j-pure b j| ≤ E) →
    ∀ b, (∑ j : Fin (2*n+1), (F (start b sample j)-F (reference b j))) =
      ∑ i : Fin (n+1), (f (dysonPaddedMatrixStarts b sample.1 i)-f (γ b i)) := by
  intro κ κNN pure start reference γ F f hRoom hEnds hStartMono hInitial b
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  obtain ⟨l,h,hAligned,hX,hY⟩ := hProvenance.exists_retained_values hG
  have hGrid (j : Fin (n+1)) (hj : j ∈ Icc (l b) (h b)) :
      start b sample (dysonPaddedRank (center b) j) = κ*dysonPaddedMatrixStarts b sample.1 j ∧
      reference b (dysonPaddedRank (center b) j) = κ*γ b j := by
    refine ⟨DysonPaddedPairWindow.normalizedStartPair_zero_apply_retained center outer gap b sample j,?_⟩
    have hInside : dysonPaddedRank (center b) j ∈ Icc lo hi := by
      rw [(hAligned b).1,(hAligned b).2]
      exact ⟨(dysonPaddedRank (center b)).monotone hj.1,(dysonPaddedRank (center b)).monotone hj.2⟩
    have hProjection := congrArg Subtype.val (projIcc_of_mem hLH hInside)
    change pure b (projIcc lo hi hLH (dysonPaddedRank (center b) j)).val = _
    rw [hProjection]
    cases b
    · exact hY j hj
    · exact hX j hj
  have hBand : l b ≤ h b := by
    apply (dysonPaddedRank (center b)).le_iff_le.mp
    rwa [← (hAligned b).1,← (hAligned b).2]
  have hNativeMono : Monotone (dysonPaddedMatrixStarts b sample.1) := by
    cases b
    · exact ascendingGOEEigenvalue_mono sample.1.2
    · exact ascendingGOEEigenvalue_mono sample.1.1
  have hγMono : Monotone (γ b) := by
    cases b
    · exact monotone_lsyGOEClassicalLocation (n+1)
    · exact monotone_freeClassicalLocation_positive_time u hs
  have hChartAt (w : Fin (2*n+1)) (hw : w ∈ Icc lo hi) :
      ∃ i ∈ Icc (l b) (h b), dysonPaddedRank (center b) i = w ∧ pure b w = κ*γ b i := by
    have hwF := Finset.mem_Icc.mpr hw
    rw [(hAligned b).1,(hAligned b).2,← map_Icc_dysonPaddedRank] at hwF
    obtain ⟨i,hi',he⟩ := Finset.mem_map.mp hwF
    have hiLocal : i ∈ Icc (l b) (h b) := Finset.mem_Icc.mp hi'
    have hId : dysonPaddedRank (center b) i = w := he
    have h := (hGrid i hiLocal).2
    rw [hId] at h
    change pure b (projIcc lo hi hLH w).val = κ*γ b i at h
    rw [congrArg Subtype.val (projIcc_of_mem hLH hw)] at h
    exact ⟨i,hiLocal,hId,h⟩
  have hChartMono : Monotone (reference b) := by
    intro i j hij
    obtain ⟨k,hk,heK,hK⟩ := hChartAt _ (projIcc lo hi hLH i).property
    obtain ⟨m,hm,heM,hM⟩ := hChartAt _ (projIcc lo hi hLH j).property
    have hOrd : (projIcc lo hi hLH i).val ≤ (projIcc lo hi hLH j).val := monotone_projIcc hLH hij
    rw [← heK,← heM] at hOrd
    change pure b (projIcc lo hi hLH i).val ≤ pure b (projIcc lo hi hLH j).val
    rw [hK,hM]
    exact mul_le_mul_of_nonneg_left (hγMono ((dysonPaddedRank (center b)).le_iff_le.mp hOrd)) hκ.le
  have hPadTail := lsy_shift_anchor_tail_of_rigidity hE hRoom (hEnds b).1 (hEnds b).2
    (hInitial b lo ⟨le_rfl,hLH⟩) (hInitial b hi ⟨hLH,le_rfl⟩)
  have hGridL := hGrid (l b) ⟨le_rfl,hBand⟩
  have hGridH := hGrid (h b) ⟨hBand,le_rfl⟩
  rw [← (hAligned b).1] at hGridL
  rw [← (hAligned b).2] at hGridH
  have hRefL : reference b lo = pure b lo := by
    change pure b (projIcc lo hi hLH lo).val = _
    exact congrArg (fun i : Fin (2*n+1) => pure b i)
      (congrArg Subtype.val (projIcc_of_mem hLH (show lo ∈ Icc lo hi from ⟨le_rfl,hLH⟩)))
  have hRefH : reference b hi = pure b hi := by
    change pure b (projIcc lo hi hLH hi).val = _
    exact congrArg (fun i : Fin (2*n+1) => pure b i)
      (congrArg Subtype.val (projIcc_of_mem hLH (show hi ∈ Icc lo hi from ⟨hLH,le_rfl⟩)))
  rw [← hRefL,← hRefH,hGridL.1,hGridL.2,hGridH.1,hGridH.2,
    show -(2*(κ*R))=κ*(-(2*R)) by ring,show 2*(κ*R)=κ*(2*R) by ring] at hPadTail
  have hLo : dysonPaddedMatrixStarts b sample.1 (l b) ≤ -(2*R) ∧ γ b (l b) ≤ -(2*R) :=
    ⟨le_of_mul_le_mul_left hPadTail.1.1 hκ,le_of_mul_le_mul_left hPadTail.1.2 hκ⟩
  have hHi : 2*R ≤ dysonPaddedMatrixStarts b sample.1 (h b) ∧ 2*R ≤ γ b (h b) :=
    ⟨le_of_mul_le_mul_left hPadTail.2.1 hκ,le_of_mul_le_mul_left hPadTail.2.2 hκ⟩
  exact lsy_padded_full_shiftPrimitive_statistic_eq_native (center b) (l b) (h b) hR ht hρ hc
    (dysonPaddedMatrixStarts b sample.1) (γ b) (start b sample) (reference b)
    hNativeMono hγMono (hStartMono b) hChartMono hLo hHi hGrid

end LevyProbe
