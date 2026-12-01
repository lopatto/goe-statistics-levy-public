module

public import Gaussian.LSYAuxiliaryGOENativeShiftIdentity
public import Gaussian.LSYPaddedSelectedNativeRawShift

/-! The pure auxiliary row produces the two original native GOE shifts. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped NNReal BigOperators

namespace LevyProbe

/-- The same selected auxiliary row collapses to the difference of the
native cutoff phases of its two literal GOE starts. Both compensating
grids have the original native parity and normalization. -/
theorem exists_eventually_lsy_auxiliaryGOE_selectedRawShift
    {ρ : ℝ≥0} (hρ : 0 < ρ)
    {B₁ τ Cmatch ω₀ ω₁ ωℓ ε εcut ξ εobs : ℝ}
    (hB₁ : 0 ≤ B₁) (hτ : 0 < τ) (hC : 0 ≤ Cmatch)
    (hω₁ : 0 < ω₁) (hJump : ω₁ < ωℓ) (hε : 0 < ε) (hCut : ε < εcut)
    (hξ : 0 ≤ ξ) (hTail : ξ < ε) (hObs : ξ+εobs < ω₁)
    (hQuad : ε+2*ξ < ω₁) (hRefs : ε < ω₀-2*(ω₁+ε))
    (hWindow : 2*(ω₁+εcut) ≤ ω₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let origin := dysonPaddedMiddle n
      let t₁ := M^(ω₁-1)
      let jump := M^ωℓ*(M*(ρ:ℝ))⁻¹
      let time := (t₁/κ).toNNReal
      let cutoff := (jump/κ).toNNReal
      let rLab := t₁*M^ε/κ
      let R := rLab/(ρ:ℝ)
      let test := goeShiftRawHeatProfileTest time ρ cutoff rLab
      let near := shortRangeIndexBlock origin ⌊M^(ω₁+εcut)⌋₊
      ∀ {s G : ℝ}, G ≤ 1 →
      ∀ (center lo₀ hi₀ : Fin (n+1)) (outer gap : ℝ) (f : ℝ → ℝ),
      let lo := dysonPaddedRank center lo₀
      let hi := dysonPaddedRank center hi₀
      ∀ hLH : lo ≤ hi,
      let F := dysonPaddedLabel center f
      (∀ x ∈ Icc (lo₀:ℝ) (hi₀:ℝ), |f x| ≤ G/16 ∧
        semicircleCumulativeMass (f x) = (x+(if Even (n+1) then (1:ℝ) else 1/2))/((n+1:ℕ):ℝ)) →
      ∀ {l L B₂ : ℝ},
      LSYMixedInterpolationChartData lo hi origin (fun _ => F) (κ*s) l L B₁ B₂ (ρ:ℝ) →
      τ*M^(ω₀-1) ≤ κ*s →
      (∀ j ∈ near, (j:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ)) →
      ⌊M^(ω₁+εcut)⌋₊ ≤ origin.val → origin.val+⌊M^(ω₁+εcut)⌋₊ < 2*n+1 →
      ∀ {E H : ℝ}, 0 ≤ E → 2*(κ*R)+E ≤ H → F lo ≤ -H → H ≤ F hi →
      ∀ w : (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n,
      let start := DysonPaddedPairWindow.normalizedStartPair
        (center:=fun _ => center) (outer:=outer) (gap:=gap) (d:=dysonPaddedMatrixStarts) (fun _ => 0)
      let ζ (b : Bool) := ∑ i : Fin (n+1), (test (dysonPaddedMatrixStarts b w.1 i)-test (lsyGOEClassicalLocation i))
      (∀ b : Bool, Monotone (start b w)) →
      (∀ b j, j ∈ Icc lo hi → |start b w j-F j| ≤ E) →
      E ≤ Cmatch*M^(ξ-1) →
      ∀ i : Fin (2*n+1), |(i:ℝ)-(origin:ℝ)| ≤ M^εobs →
        |(M*(ρ:ℝ))*(∑ j ∈ near, (M⁻¹*truncatedCauchyLabelDensity t₁.toNNReal ρ jump.toNNReal
          (((i:ℝ)-(j:ℝ))/M))*(start true w j-start false w j))-(ζ true-ζ false)| ≤ C*M^(-c) := by
  obtain ⟨C,c,hC₀,hc,hCollapse⟩ := exists_eventually_lsy_selectedShift_collapse
    hρ hB₁ hτ hC hω₁ hJump hε hCut hξ hTail hObs hQuad hRefs hWindow
  have hMTop : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro d
    filter_upwards [eventually_ge_atTop d] with n hn
    omega
  refine ⟨C,c,hC₀,hc,?_⟩
  filter_upwards [hMTop.eventually hCollapse, eventually_lsy_padded_native_label_primitive_clock
    hρ hω₁.le hJump hε.le] with n hCollapse hClock
  intro M κ origin t₁ jump time cutoff rLab R test near s G hG center lo₀ hi₀ outer gap f lo hi hLH F hRank
    l L B₂ hChart hSource hNear hFitL hFitR E H hE hRoom hLeft hRight w start ζ hMono hMatch hEB i hi'
  have hM : 0 < M := by unfold M; positivity
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  let κNN : ℝ≥0 := ⟨κ,hκ.le⟩
  have hρ' : 0 < (ρ:ℝ) := hρ
  obtain ⟨hTime,hCutoff,hR,_,hTimeEq,hCutEq,hRadius,hFEq⟩ := hClock
  have ht : 0 < time := (Real.rpow_pos_of_pos (by positivity : 0 < ((n+1:ℕ):ℝ)) _).trans_le hTime
  let ref (j : Fin (2*n+1)) := F (projIcc lo hi hLH j).val
  obtain ⟨hMonoRef,hRef⟩ := lsyShift_clippedChart_monotone_and_eq hLH
    ((hChart.chart 0 ⟨le_rfl,zero_le_one⟩).1)
  have hData (j : Fin (2*n+1)) (hj : j ∈ near) :
      (j:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ) ∧ ref j = F j ∧ ref j = F j ∧
        |start true w j-ref j| ≤ Cmatch*M^(ξ-1) ∧ |start false w j-ref j| ≤ Cmatch*M^(ξ-1) := by
    have hj' := hNear j hj
    have hjMem : j ∈ Icc lo hi := ⟨by exact_mod_cast hj'.1.le,by exact_mod_cast hj'.2.le⟩
    have href : ref j = F j := hRef j hjMem
    refine ⟨hj',href,href,?_,?_⟩
    · rw [href]; exact (hMatch true j hjMem).trans hEB
    · rw [href]; exact (hMatch false j hjMem).trans hEB
  have hShift := hCollapse origin lo hi hFitL hFitR (fun _ => F) hChart hSource
    (start true w) (start false w) ref ref (hMono true) (hMono false) hMonoRef hMonoRef hData i hi'
  let φ := cutoffShiftPrimitive (scaledShiftCutoff (κ*R)) (truncatedCauchyLebesgueDensity (κNN*time) ρ (κNN*cutoff))
  have hTimePower : M^(ω₁+ε)/M = t₁*M^ε := by
    unfold t₁
    rw [← Real.rpow_add hM,show ω₁-1+ε = ω₁+ε-1 by ring]
    rw [Real.rpow_sub hM,Real.rpow_one]
  have hScale : goeShiftRawHeatProfileTest t₁.toNNReal ρ jump.toNNReal (M^(ω₁+ε)/M) = φ := by
    unfold φ
    rw [hTimeEq,hCutEq]
    have heq : (ρ:ℝ)*(κ*R) = M^(ω₁+ε)/M := by
      rw [hRadius,hTimePower,mul_div_cancel₀ _ hρ'.ne']
    rw [← heq]
    exact goeShiftRawHeatProfileTest_eq_physical_cutoff hρ _
  have hId := lsy_padded_native_shift_identity_of_commonGOE_chart hG center lo₀ hi₀ outer gap f hRank w
    hR hE ht hρ (ht.trans_le hCutoff) hLH hRoom hLeft hRight hMono hMatch
  have hIdent (b : Bool) : (∑ j : Fin (2*n+1), (φ (start b w j)-φ (ref j))) = ζ b := by
    change _ = ∑ j : Fin (n+1), (test (dysonPaddedMatrixStarts b w.1 j)-test (lsyGOEClassicalLocation j))
    have hF : test = cutoffShiftPrimitive (scaledShiftCutoff R)
        (truncatedCauchyLebesgueDensity time ρ cutoff) := hFEq
    rw [hF]
    exact hId b
  have hInner : (∑ j : Fin (2*n+1), ((φ (start true w j)-φ (ref j))-
      (φ (start false w j)-φ (ref j)))) = ζ true-ζ false := by
    rw [Finset.sum_sub_distrib]
    exact congrArg₂ Sub.sub (hIdent true) (hIdent false)
  change |(M*(ρ:ℝ))*(∑ j ∈ near, (M⁻¹*truncatedCauchyLabelDensity t₁.toNNReal ρ jump.toNNReal
      (((i:ℝ)-(j:ℝ))/M))*(start true w j-start false w j))-
        (∑ j : Fin (2*n+1), ((goeShiftRawHeatProfileTest t₁.toNNReal ρ jump.toNNReal (M^(ω₁+ε)/M) (start true w j)-
          goeShiftRawHeatProfileTest t₁.toNNReal ρ jump.toNNReal (M^(ω₁+ε)/M) (ref j))-
          (goeShiftRawHeatProfileTest t₁.toNNReal ρ jump.toNNReal (M^(ω₁+ε)/M) (start false w j)-
          goeShiftRawHeatProfileTest t₁.toNNReal ρ jump.toNNReal (M^(ω₁+ε)/M) (ref j))))| ≤ C*M^(-c) at hShift
  rwa [hScale,hInner] at hShift

end LevyProbe
