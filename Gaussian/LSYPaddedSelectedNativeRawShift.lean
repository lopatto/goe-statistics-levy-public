module

public import Gaussian.LSYSelectedMeasuredShift
public import Gaussian.LSYPaddedNativeShiftIdentity
public import Gaussian.LSYPaddedNativeLabelShiftProbability

/-! The selected padded Cauchy row approximates exactly the pair of native raw heat phases. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal BigOperators Topology

namespace LevyProbe

/-- A uniform second derivative envelope can be enlarged without
changing any chart values or any of its other hypotheses. -/
theorem LSYMixedInterpolationChartData.mono_secondEnvelope {m : ℕ}
    {lo hi origin : Fin m} {ψ : ℝ → ℝ → ℝ} {t₀ l L B₁ B₁' B₂ ρ : ℝ}
    (h : LSYMixedInterpolationChartData lo hi origin ψ t₀ l L B₁ B₂ ρ)
    (ht : 0 ≤ t₀) (hB : B₁ ≤ B₁') :
    LSYMixedInterpolationChartData lo hi origin ψ t₀ l L B₁' B₂ ρ := by
  refine ⟨h.jointContinuous,h.center,?_⟩
  intro α hα
  obtain ⟨hm,hl,hD⟩ := h.chart α hα
  refine ⟨hm,hl,?_⟩
  intro v hv
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hD v hv
  exact ⟨h₁,h₂,h₃,h₄,h₅.trans (div_le_div_of_nonneg_right hB (by positivity)),h₆⟩

/-- On the actual padded starting chart, the scalar produced by the
selected near row uses precisely the two original native shift phases.
The native phase retains the law and cutoff of each original start. -/
theorem exists_eventually_lsy_padded_selected_native_rawShift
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
      let f := goeShiftRawHeatProfileTest time ρ cutoff rLab
      let near := shortRangeIndexBlock origin ⌊M^(ω₁+εcut)⌋₊
      ∀ (u : UpperEntries (n+1)) {s G : ℝ}, 0 < s → G ≤ 1 →
      ∀ (center : Bool → Fin (n+1)) (outer gap : ℝ) (lo hi : Fin (2*n+1)), lo ≤ hi →
      ∀ (X Y : ℝ → ℝ), LSYPaddedNativeChartProvenance u s G center lo hi X Y →
      let ψ := fun α => affineSpectralPosition Y (fun j => X j-Y j) α
      ∀ {l L B₂ : ℝ},
      LSYMixedInterpolationChartData lo hi origin ψ (κ*s) l L B₁ B₂ (ρ:ℝ) →
      τ*M^(ω₀-1) ≤ κ*s →
      (∀ j ∈ near, (j:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ)) →
      ⌊M^(ω₁+εcut)⌋₊ ≤ origin.val → origin.val+⌊M^(ω₁+εcut)⌋₊ < 2*n+1 →
      ∀ {E H : ℝ}, 0 ≤ E → 2*(κ*R)+E ≤ H →
      (∀ b : Bool, (if b then X else Y) lo ≤ -H ∧ H ≤ (if b then X else Y) hi) →
      ∀ w : (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n,
      let start := DysonPaddedPairWindow.normalizedStartPair
        (center:=center) (outer:=outer) (gap:=gap) (d:=dysonPaddedMatrixStarts) (fun _ => 0)
      let γ (b : Bool) (i : Fin (n+1)) :=
        if b then freeClassicalLocation u s i else lsyGOEClassicalLocation i
      let ζ (b : Bool) := ∑ i : Fin (n+1), (f (dysonPaddedMatrixStarts b w.1 i)-f (γ b i))
      (∀ b : Bool, Monotone (start b w)) →
      (∀ b j, j ∈ Icc lo hi → |start b w j-(if b then X else Y) j| ≤ E) →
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
  intro M κ origin t₁ jump time cutoff rLab R f near u s G hs hG center outer gap lo hi hLH
    X Y hProv ψ l L B₂ hChart hSource hNear hFitL hFitR E H hE hRoom hEnds w start γ ζ hMono hMatch hEB i hi'
  have hM : 0 < M := by unfold M; positivity
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  let κNN : ℝ≥0 := ⟨κ,hκ.le⟩
  have hρ' : 0 < (ρ:ℝ) := hρ
  obtain ⟨hTime,hCutoff,hR,_,hTimeEq,hCutEq,hRadius,hFEq⟩ := hClock
  have ht : 0 < time := (Real.rpow_pos_of_pos (by positivity : 0 < ((n+1:ℕ):ℝ)) _).trans_le hTime
  let a (j : Fin (2*n+1)) := X (projIcc lo hi hLH j).val
  let b (j : Fin (2*n+1)) := Y (projIcc lo hi hLH j).val
  have hα₁ : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hα₀ : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hOne (v : ℝ) : ψ 1 v = X v := by unfold ψ affineSpectralPosition; ring
  have hZero (v : ℝ) : ψ 0 v = Y v := by unfold ψ affineSpectralPosition; ring
  have hX : StrictMonoOn X (Icc (lo:ℝ) (hi:ℝ)) := (funext hOne) ▸ (hChart.chart 1 hα₁).1
  have hY : StrictMonoOn Y (Icc (lo:ℝ) (hi:ℝ)) := (funext hZero) ▸ (hChart.chart 0 hα₀).1
  obtain ⟨ha,hA⟩ := lsyShift_clippedChart_monotone_and_eq hLH hX
  obtain ⟨hb,hB⟩ := lsyShift_clippedChart_monotone_and_eq hLH hY
  have hData (j : Fin (2*n+1)) (hj : j ∈ near) :
      (j:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ) ∧ a j = ψ 1 j ∧ b j = ψ 0 j ∧
        |start true w j-a j| ≤ Cmatch*M^(ξ-1) ∧ |start false w j-b j| ≤ Cmatch*M^(ξ-1) := by
    have hj' := hNear j hj
    have hjMem : j ∈ Icc lo hi := ⟨by exact_mod_cast hj'.1.le,by exact_mod_cast hj'.2.le⟩
    have haj : a j = X j := hA j hjMem
    have hbj : b j = Y j := hB j hjMem
    refine ⟨hj',haj.trans (hOne j).symm,hbj.trans (hZero j).symm,?_,?_⟩
    · rw [haj]
      exact (hMatch true j hjMem).trans hEB
    · rw [hbj]
      exact (hMatch false j hjMem).trans hEB
  have hShift := hCollapse origin lo hi hFitL hFitR ψ hChart hSource
    (start true w) (start false w) a b (hMono true) (hMono false) ha hb hData i hi'
  let g := cutoffShiftPrimitive (scaledShiftCutoff (κ*R)) (truncatedCauchyLebesgueDensity (κNN*time) ρ (κNN*cutoff))
  have hTimePower : M^(ω₁+ε)/M = t₁*M^ε := by
    unfold t₁
    rw [← Real.rpow_add hM,show ω₁-1+ε = ω₁+ε-1 by ring]
    rw [Real.rpow_sub hM,Real.rpow_one]
  have hScaleG : goeShiftRawHeatProfileTest t₁.toNNReal ρ jump.toNNReal (M^(ω₁+ε)/M) = g := by
    unfold g
    rw [hTimeEq,hCutEq]
    have heq : (ρ:ℝ)*(κ*R) = M^(ω₁+ε)/M := by
      rw [hRadius,hTimePower,mul_div_cancel₀ _ hρ'.ne']
    rw [← heq]
    exact goeShiftRawHeatProfileTest_eq_physical_cutoff hρ _
  have hId := lsy_padded_native_shift_identity_of_chart u hs hG center outer gap hLH hProv w
    hR hE ht hρ (ht.trans_le hCutoff) hRoom hEnds hMono hMatch
  have hIdent (b : Bool) :
      ∑ j : Fin (2*n+1), (g (start b w j)-g ((if b then X else Y) (projIcc lo hi hLH j).val)) = ζ b := by
    change _ = ∑ j : Fin (n+1), (f (dysonPaddedMatrixStarts b w.1 j)-f (γ b j))
    have hF : f = cutoffShiftPrimitive (scaledShiftCutoff R)
        (truncatedCauchyLebesgueDensity time ρ cutoff) := hFEq
    rw [hF]
    exact hId b
  have hInner : (∑ j : Fin (2*n+1), ((g (start true w j)-g (a j))-
      (g (start false w j)-g (b j)))) = ζ true-ζ false := by
    rw [Finset.sum_sub_distrib]
    exact congrArg₂ Sub.sub (hIdent true) (hIdent false)
  change |(M*(ρ:ℝ))*(∑ j ∈ near, (M⁻¹*truncatedCauchyLabelDensity t₁.toNNReal ρ jump.toNNReal
      (((i:ℝ)-(j:ℝ))/M))*(start true w j-start false w j))-
        (∑ j : Fin (2*n+1), ((goeShiftRawHeatProfileTest t₁.toNNReal ρ jump.toNNReal (M^(ω₁+ε)/M) (start true w j)-
          goeShiftRawHeatProfileTest t₁.toNNReal ρ jump.toNNReal (M^(ω₁+ε)/M) (a j))-
          (goeShiftRawHeatProfileTest t₁.toNNReal ρ jump.toNNReal (M^(ω₁+ε)/M) (start false w j)-
          goeShiftRawHeatProfileTest t₁.toNNReal ρ jump.toNNReal (M^(ω₁+ε)/M) (b j))))| ≤ C*M^(-c) at hShift
  rwa [hScaleG,hInner] at hShift

end LevyProbe
