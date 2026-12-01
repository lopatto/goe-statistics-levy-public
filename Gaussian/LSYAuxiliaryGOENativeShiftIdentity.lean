module

public import Gaussian.LSYPaddedNativeShiftIdentity
public import Gaussian.LSYDeformedShiftCutoff

/-! Native cutoff shifts for both sources of the pure GOE comparison. -/

@[expose] public section

noncomputable section

open Set
open scoped NNReal BigOperators

namespace LevyProbe

/-- The pure auxiliary chart at both endpoints is the same exact native
GOE classical grid. The normalized cutoff statistic equals the original
native GOE statistic on the full ranks when the cutoff fits the chart. -/
theorem lsy_padded_native_shift_identity_of_commonGOE_chart {n : ℕ}
    {G : ℝ} (hG : G ≤ 1) (center lo₀ hi₀ : Fin (n+1)) (outer gap : ℝ)
    (f : ℝ → ℝ)
    (hRank : ∀ x ∈ Icc (lo₀:ℝ) (hi₀:ℝ), |f x| ≤ G/16 ∧
      semicircleCumulativeMass (f x) = (x+(if Even (n+1) then (1:ℝ) else 1/2))/((n+1:ℕ):ℝ))
    (sample : (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n)
    {R E H : ℝ} (hR : 0 < R) (hE : 0 ≤ E)
    {time density cutoff : ℝ≥0} (ht : 0 < time) (hρ : 0 < density) (hc : 0 < cutoff) :
    let κ := dysonPaddedEnergyScale n
    let κNN : ℝ≥0 := ⟨κ,(dysonPaddedEnergyScale_pos n).le⟩
    let lo := dysonPaddedRank center lo₀
    let hi := dysonPaddedRank center hi₀
    ∀ hlohi : lo ≤ hi,
    let F := dysonPaddedLabel center f
    let ref (j : Fin (2*n+1)) := F (projIcc lo hi hlohi j).val
    let start := DysonPaddedPairWindow.normalizedStartPair
      (center:=fun _ => center) (outer:=outer) (gap:=gap) (d:=dysonPaddedMatrixStarts) (fun _ => 0)
    let φ := cutoffShiftPrimitive (scaledShiftCutoff (κ*R))
      (truncatedCauchyLebesgueDensity (κNN*time) density (κNN*cutoff))
    let test := cutoffShiftPrimitive (scaledShiftCutoff R) (truncatedCauchyLebesgueDensity time density cutoff)
    2*(κ*R)+E ≤ H → F lo ≤ -H → H ≤ F hi →
    (∀ b, Monotone (start b sample)) →
    (∀ b j, j ∈ Icc lo hi → |start b sample j-F j| ≤ E) →
    ∀ b, (∑ j : Fin (2*n+1), (φ (start b sample j)-φ (ref j))) =
      ∑ i : Fin (n+1), (test (dysonPaddedMatrixStarts b sample.1 i)-test (lsyGOEClassicalLocation i)) := by
  intro κ κNN lo hi hlohi F ref start φ test hRoom hLeft hRight hMono hStart b
  have hκ := dysonPaddedEnergyScale_pos n
  have hLH : lo₀ ≤ hi₀ := (dysonPaddedRank center).le_iff_le.mp hlohi
  have hf (i : Fin (n+1)) (hi : i ∈ Icc lo₀ hi₀) : lsyGOEClassicalLocation i = f i := by
    have hi' : (i:ℝ) ∈ Icc (lo₀:ℝ) (hi₀:ℝ) := ⟨by exact_mod_cast hi.1,by exact_mod_cast hi.2⟩
    have h := (hRank i hi').1
    apply lsyGOEClassicalLocation_eq_of_bulk_rank i (abs_lt.mp (h.trans_lt ?_)) (hRank i hi').2
    linarith only [hG]
  have hGrid (i : Fin (n+1)) (hi' : i ∈ Icc lo₀ hi₀) :
      start b sample (dysonPaddedRank center i) = κ*dysonPaddedMatrixStarts b sample.1 i ∧
      ref (dysonPaddedRank center i) = κ*lsyGOEClassicalLocation i := by
    refine ⟨DysonPaddedPairWindow.normalizedStartPair_zero_apply_retained (fun _ => center) outer gap b sample i,?_⟩
    have hIn : dysonPaddedRank center i ∈ Icc lo hi :=
      ⟨(dysonPaddedRank center).monotone hi'.1,(dysonPaddedRank center).monotone hi'.2⟩
    change F (projIcc lo hi hlohi (dysonPaddedRank center i)).val = _
    rw [congrArg Subtype.val (projIcc_of_mem hlohi hIn)]
    change dysonPaddedLabel center f (dysonPaddedRank center i:ℝ) = _
    rw [dysonPaddedLabel_apply_embedded,hf i hi']
  have hRef (j : Fin (2*n+1)) : ∃ i ∈ Icc lo₀ hi₀,
      dysonPaddedRank center i = (projIcc lo hi hlohi j).val ∧ ref j = κ*lsyGOEClassicalLocation i := by
    have hIn := Finset.mem_Icc.mpr (projIcc lo hi hlohi j).property
    change (projIcc lo hi hlohi j).val ∈ Finset.Icc (dysonPaddedRank center lo₀) (dysonPaddedRank center hi₀) at hIn
    rw [← map_Icc_dysonPaddedRank] at hIn
    obtain ⟨i,hiNative,he⟩ := Finset.mem_map.mp hIn
    have hEq := (hGrid i (Finset.mem_Icc.mp hiNative)).2
    change dysonPaddedRank center i = (projIcc lo _ hlohi j).val at he
    rw [he] at hEq
    change F (projIcc lo hi hlohi ((projIcc lo hi hlohi j).val)).val = _ at hEq
    rw [congrArg Subtype.val (projIcc_of_mem hlohi (projIcc lo hi hlohi j).property)] at hEq
    exact ⟨i,Finset.mem_Icc.mp hiNative,he,hEq⟩
  have hRefMono : Monotone ref := by
    intro i j hij
    obtain ⟨k,_,hk,hkr⟩ := hRef i
    obtain ⟨l,_,hl,hlr⟩ := hRef j
    have hOrd : (projIcc lo hi hlohi i).val ≤ (projIcc lo hi hlohi j).val := monotone_projIcc hlohi hij
    rw [← hk,← hl] at hOrd
    rw [hkr,hlr]
    exact mul_le_mul_of_nonneg_left (monotone_lsyGOEClassicalLocation (n+1)
      ((dysonPaddedRank center).le_iff_le.mp hOrd)) hκ.le
  have hNative : Monotone (dysonPaddedMatrixStarts b sample.1) := by
    cases b
    · exact ascendingGOEEigenvalue_mono sample.1.2
    · exact ascendingGOEEigenvalue_mono sample.1.1
  have hTail := lsy_shift_anchor_tail_of_rigidity hE hRoom hLeft hRight
    (hStart b lo ⟨le_rfl,hlohi⟩) (hStart b hi ⟨hlohi,le_rfl⟩)
  have hGL := hGrid lo₀ ⟨le_rfl,hLH⟩
  have hGR := hGrid hi₀ ⟨hLH,le_rfl⟩
  change start b sample lo = _ ∧ ref lo = _ at hGL
  change start b sample hi = _ ∧ ref hi = _ at hGR
  have hRefL : ref lo = F lo := by
    exact congrArg (fun j : Fin (2*n+1) => F j)
      (congrArg Subtype.val (projIcc_of_mem hlohi (show lo ∈ Icc lo hi from ⟨le_rfl,hlohi⟩)))
  have hRefR : ref hi = F hi := by
    exact congrArg (fun j : Fin (2*n+1) => F j)
      (congrArg Subtype.val (projIcc_of_mem hlohi (show hi ∈ Icc lo hi from ⟨hlohi,le_rfl⟩)))
  rw [← hRefL,← hRefR,hGL.1,hGL.2,hGR.1,hGR.2,
    show -(2*(κ*R))=κ*(-(2*R)) by ring,show 2*(κ*R)=κ*(2*R) by ring] at hTail
  have hLo : dysonPaddedMatrixStarts b sample.1 lo₀ ≤ -(2*R) ∧ lsyGOEClassicalLocation lo₀ ≤ -(2*R) :=
    ⟨le_of_mul_le_mul_left hTail.1.1 hκ,le_of_mul_le_mul_left hTail.1.2 hκ⟩
  have hHi : 2*R ≤ dysonPaddedMatrixStarts b sample.1 hi₀ ∧ 2*R ≤ lsyGOEClassicalLocation hi₀ :=
    ⟨le_of_mul_le_mul_left hTail.2.1 hκ,le_of_mul_le_mul_left hTail.2.2 hκ⟩
  exact lsy_padded_full_shiftPrimitive_statistic_eq_native center lo₀ hi₀ hR ht hρ hc
    (dysonPaddedMatrixStarts b sample.1) lsyGOEClassicalLocation (start b sample) ref
    hNative (monotone_lsyGOEClassicalLocation (n+1)) (hMono b) hRefMono hLo hHi hGrid

end LevyProbe
