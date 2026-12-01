module

public import Gaussian.LSYPaddedOriginalRigidity
public import Gaussian.LSYStartWideAnchorFrame
public import Gaussian.LSYPaddedMixedChartData
public import Gaussian.DysonPaddedReferenceClocks
public import Gaussian.DysonPaddedTraceTrack
public import Gaussian.CommonRestrictedGoodEvent

/-! The measured original padded reference on the full native-plus-Brownian carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace LevyProbe

/-- The literal original start spectra determine both measured wide reference paths.
The probability loss only comes from the original padded initial event and rigidity.
The same paths and rates remain available independently of the future rank driver. -/
theorem exists_eventually_lsy_padded_originalAnchors_and_nativeChart
    {δ A σ ε τ q q' D η K ω₀ ω₁ : ℝ} (hδ : 0 < δ) (hA : 1 < A)
    (hε : 0 < ε) (hσ : 0 < σ) (hσe : σ < min (ε/2) (1/4))
    (hτ : 0 < τ) (hq : 0 < q) (hqq' : q < q') (hq' : q' < 1) (hD : 0 ≤ D)
    (hη : 0 < η) (hK : 0 ≤ K) (hω₀ : 0 < ω₀) (hω₀₁ : ω₀ ≤ 1)
    (hω₁ : 0 ≤ ω₁) (hGap : ω₁ ≤ ω₀/2) :
    let Cghost := max (A+3) 5
    ∃ l L B₁ B₂ U B V Wtrace a rCut c H r C : ℝ, ∃ kHeight : ℕ,
      0 < l ∧ 0 < L ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 < U ∧ 0 < B ∧ 0 < V ∧ 0 < Wtrace ∧ 0 < a ∧ 0 < rCut ∧
      0 < c ∧ L*c ≤ 1 ∧ 0 < H ∧ 0 < r ∧ r ≤ 1 ∧ 8*r ≤ a ∧ 4*r ≤ q*a ∧
      ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g : ℝ) (t₀ : ℝ≥0),
        0 < G → G ≤ ((n+1:ℕ):ℝ)^(-δ) → ((n+1:ℕ):ℝ)^(δ-1) ≤ g →
        RegularAt u 0 G g 10 A → ((n+1:ℕ):ℝ)^δ*g ≤ (t₀:ℝ) →
        (t₀:ℝ) ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 → (∀ i j, i ≠ j → symmetricFill u i j = 0) →
        η*((n+1:ℕ):ℝ)^(ω₀-1) ≤ (t₀:ℝ) →
        ∀ (ix iy : Fin (n+1)), iy.val = n/2 → freeClassicalLocation u (t₀:ℝ) ix = 0 →
          freeDensity u t₀ 0 = semicircleDensity 0 →
        let center : Bool → Fin (n+1) := fun b => if b then ix else iy
        let N := ((n+1:ℕ):ℝ)
        let M := ((2*n+1:ℕ):ℝ)
        let κ := dysonPaddedEnergyScale n
        let p := if Even (n+1) then (1:ℝ) else 1/2
        let Seed := UpperEntries (n+1) × UpperEntries (n+1)
        let Label := Icc (0:ℝ) 1
        let P := (gaussianFrom u (t₀:ℝ)).prod (goe (n+1))
        let outer := 2*N^(Cghost+200)
        let gap := N^5
        ∃ lo hi : Fin (2*n+1), ∃ X Y : ℝ → ℝ, ∃ hCut : lo < hi,
          let ψ (a : ℝ) := affineSpectralPosition Y (fun x => X x-Y x) a
          dysonPaddedMiddle n ∈ Icc lo hi ∧ Continuous X ∧ Continuous Y ∧
          (∀ a₀ ∈ Label, ψ a₀ lo ≤ -(a*(κ*G)) ∧ a*(κ*G) ≤ ψ a₀ hi ∧
            ∀ x ∈ Icc (lo:ℝ) (hi:ℝ), |ψ a₀ x| ≤ κ*G/16) ∧
          LSYPaddedNativeChartProvenance u (t₀:ℝ) G center lo hi X Y ∧
          ∃ hChart : LSYMixedInterpolationChartData lo hi (dysonPaddedMiddle n)
            ψ (κ*(t₀:ℝ)) l L B₁ B₂ (semicircleDensity 0),
          ∀ {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q],
          ∀ R : DysonPaddedPairWindow P Q 1 center outer gap dysonPaddedMatrixStarts,
          ∀ (T : ℝ) (hT : 0 < T), T ≤ N^(-τ)*(t₀:ℝ) → T ≤ K*N^(ω₁-1) →
            let S := κ*T
            let J := Icc (0:ℝ) S
            let X₀ := DysonPaddedPairWindow.normalizedStartPair
              (center:=center) (outer:=outer) (gap:=gap) (d:=dysonPaddedMatrixStarts) (fun _ => 0)
            let d (v : Seed × Label) :=
              affineSpectralPosition (X₀ false (v.1,0)) (X₀ true (v.1,0)-X₀ false (v.1,0)) v.2.val
            let μ (v : Seed × Label) := interpolationReferenceMeasure p lo hi (ψ v.2.val) (d v)
            let hProb (v : Seed × Label) : IsProbabilityMeasure (μ v) :=
              isProbabilityMeasure_interpolationReferenceMeasure
                (by dsimp [p]; split <;> norm_num) (by dsimp [p]; split <;> norm_num) hCut
                (hChart.jointContinuous.comp (continuous_const.prodMk continuous_id)).measurable (d v)
            let rank (i : Fin (2*n+1)) := ((i:ℝ)+p)/M
            let γ (v : Seed × Label) (s : ℝ) (i : Fin (2*n+1)) := classicalSpectralLocation (fun x => (freeSpectralMeasureLaw (μ v) s).real (Iic x)) (rank i)
            let W := M*c*(r*(κ*G))/8
            ∃ il iu : Fin (2*n+1), ∃ hInner : il ≤ iu,
              (∀ i, i ∈ Icc il iu ↔ |(i:ℝ)-(dysonPaddedMiddle n:ℝ)| ≤ W) ∧
              ∃ Γ rates : Seed × Label → Fin (2*n+1) → C(J,ℝ),
              ∃ good : Set (Seed × DysonPaddedBrownianSamples n),
                Measurable Γ ∧ Measurable rates ∧ (∀ v t, Monotone (fun i => Γ v i t)) ∧
                MeasurableSet good ∧ (P.prod Q).real goodᶜ ≤ M^(-(D+2))+M^(-(D+2))+M^(-D) ∧
                ∀ ω ∈ good, ∀ a₀ : Label,
                  let v := (ω.1,a₀)
                  CanonicalMixedBulkWindow (μ v) 0 (r*(κ*G)) S (κ*(t₀:ℝ)) c H (3/4) U B (semicircleDensity 0) ∧
                  (∀ i ∈ Icc il iu, (i:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ) ∧
                    CanonicalMixedInnerAnchorData (μ v) 0 (r*(κ*G)) S (rank i) (ψ a₀.val i)) ∧
                  Monotone (d v) ∧ (∀ i ∈ Icc lo hi, |d v i-ψ a₀.val i| ≤ M^(σ/2-1)) ∧
                  lsyPaddedLocalPoleBounds (μ v) (Icc (q'*ψ a₀.val lo) (q'*ψ a₀.val hi))
                    (κ*(t₀:ℝ)) (rCut*(κ*G)) L U B V ∧
                  (μ v).real (Iic 0) = rank (dysonPaddedMiddle n) ∧
                  γ v 0 (dysonPaddedMiddle n) = 0 ∧ M^(ω₀/2) ≤ W ∧
                  (∀ t : J, ∀ i : Fin (2*n+1), |(i:ℝ)-(dysonPaddedMiddle n:ℝ)| ≤ M^(ω₀/2) →
                    |γ v t.val i-γ v t.val (dysonPaddedMiddle n)-(((i:ℝ)-(dysonPaddedMiddle n:ℝ))/M)/
                      semicircleDensity 0| ≤ C/M) ∧
                  ∀ t : J,
                    (∀ i, Γ v i t = γ v t.val (projIcc il iu hInner i).val ∧
                      (0 < t.val → rates v i t = (freeSpectralMeasureStieltjes (μ v) t.val (Γ v i t:ℂ)).re) ∧
                      HasDerivWithinAt (fun s => Γ v i (projIcc 0 S (mul_nonneg (dysonPaddedEnergyScale_pos n).le hT.le) s))
                        (-(rates v i t)) J t.val) ∧
                    (∀ i ∈ Icc il iu, |R.normalizedTraceTrack (fun _ => 0) ω a₀.val t.val i-Γ v i t| ≤ M^(ε-1)) ∧
                    (∀ E ∈ Icc (q'*ψ a₀.val lo) (q'*ψ a₀.val hi), ∀ η ∈ Icc (M^(σ-1)) (M^kHeight),
                      let w := (E:ℂ)+(η:ℂ)*Complex.I
                      ‖stieltjesVector (R.normalizedTraceTrack (fun _ => 0) ω a₀.val t.val) w-
                        freeSpectralMeasureStieltjes (μ v) t.val w‖ ≤ Wtrace*M^σ/(M*η)) ∧
                    (∀ i, |R.normalizedTraceTrack (fun _ => 0) ω a₀.val t.val i| ≤ M^(Cghost+203)) ∧
                    ∀ i j, HasDerivWithinAt
                      (fun s => Γ v j (projIcc 0 S (mul_nonneg (dysonPaddedEnergyScale_pos n).le hT.le) s)-Γ v i (projIcc 0 S (mul_nonneg (dysonPaddedEnergyScale_pos n).le hT.le) s))
                      (rates v i t-rates v j t) J t.val ∧
                      (i ≤ j →
                      let r₀ := rank (projIcc il iu hInner i).val
                      let r₁ := rank (projIcc il iu hInner j).val
                      (r₁-r₀)/H ≤ Γ v j t-Γ v i t ∧ Γ v j t-Γ v i t ≤ (r₁-r₀)/c) ∧
                      |rates v j t-rates v i t| ≤ (B/((3/4)*(κ*(t₀:ℝ))))*|Γ v j t-Γ v i t| := by
  intro Cghost
  obtain ⟨L,l,B₁,B₂,Wtrace,U,B,V,a,rCut,kHeight,hL,hl,hB₁,hB₂,hWtrace,hU,hB,hV,ha,hrCut,hA8⟩ :=
    exists_eventually_lsy_padded_originalRigidity_and_nativeChart hδ hA hε hσ hσe hτ hq hqq' hq' hD
  let r := min (1/16 : ℝ) (min (a/8) (q*a/4))
  have hr : 0 < r := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hr₁ : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hr₈ : 8*r ≤ a := by
    have h := (min_le_right (1/16 : ℝ) (min (a/8) (q*a/4))).trans (min_le_left _ _)
    linarith only [h]
  have hr₄ : 4*r ≤ q*a := by
    have h := (min_le_right (1/16 : ℝ) (min (a/8) (q*a/4))).trans (min_le_right _ _)
    linarith only [h]
  let c := min (1/L) (L⁻¹/Real.pi)
  let H := max (1/l) (U/Real.pi)
  let b : ℝ := 3/4
  let C := (max (B₁/l^3) (B/(b*Real.pi))/c^3+(H*B/b)/c^2*K)/(η/2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hLc : L*c ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (min_le_left (1/L) (L⁻¹/Real.pi)) hL.le).trans_eq ?_
    field_simp
  have hH : 0 < H := (by positivity : 0 < 1/l).trans_le (le_max_left _ _)
  let β := σ/2
  have hβ : β < 1/2 := (half_lt_self hσ).trans
    ((hσe.trans_le (min_le_right _ _)).trans (by norm_num))
  have hFrame := eventually_lsy_startWideAnchorFrame_of_poles (B₂:=B₂) (β:=β)
    (δ:=δ/4) (τ:=η/2) (κ:=r) (K:=K) (ω₀:=ω₀) (ω₁:=ω₁)
    (by positivity) hl hL hB₁ hU.le hB.le hr hr₁ hr₈ hq hr₄ (half_pos hη) hK hβ hω₀ hGap
  have hMTop : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with n hn
    omega
  refine ⟨l,L,B₁,B₂,U,B,V,Wtrace,a,rCut,c,H,r,C,kHeight,
    hl,hL,hB₁,hB₂,hU,hB,hV,hWtrace,ha,hrCut,hc,hLc,hH,hr,hr₁,hr₈,hr₄,?_⟩
  filter_upwards [hA8,hMTop.eventually hFrame,eventually_dysonPadded_referenceClock_upper hδ] with
    n hA8 hFrame hSource
  intro u G g t₀ hG hGδ hg hReg ht₀₁ ht₀₂ hDiag hBase ix iy hIy hCenter hDens
    center N M κ p Seed Label P outer gap
  obtain ⟨lo,hi,X,Y,hCut,hMiddle,hX,hY,hX₀,hY₀,hChart,hNativeChart,hA8Data⟩ :=
    hA8 u G g t₀ hG hGδ hg hReg ht₀₁ ht₀₂ hDiag ix iy hIy hCenter hDens
  let ψ (a : ℝ) := affineSpectralPosition Y (fun x => X x-Y x) a
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  have hκG : 0 < κ*G := mul_pos hκ hG
  have hEnd (a₀ : ℝ) (ha₀ : a₀ ∈ Icc 0 1) :
      ψ a₀ lo ≤ -(a*(κ*G)) ∧ a*(κ*G) ≤ ψ a₀ hi := by
    exact ⟨(hChart a₀ ha₀).1,(hChart a₀ ha₀).2.1⟩
  have hSmooth : LSYMixedInterpolationChartData lo hi (dysonPaddedMiddle n)
      ψ (κ*(t₀:ℝ)) l L B₁ B₂ (semicircleDensity 0) := by
    apply lsy_padded_mixedInterpolationChartData hCut hMiddle hX hY hX₀ hY₀ hκG ha
    intro α hα
    obtain ⟨hL,hR,_,hM,_,hLip,hMatch,hProf⟩ := hChart α hα
    exact ⟨hL,hR,hM,hLip,hMatch,hProf⟩
  refine ⟨lo,hi,X,Y,hCut,hMiddle,hX,hY,?_,hNativeChart,hSmooth,?_⟩
  · intro a ha
    exact ⟨(hEnd a ha).1,(hEnd a ha).2,(hChart a ha).2.2.2.2.1⟩
  intro Q _ R T hT hShort hNum S J X₀ d μ hProb rank γ W
  let QP := P.prod Q
  have hS : 0 < S := mul_pos hκ hT
  have hTime := dysonPadded_clock_power_bounds n hK hη.le hω₀₁ hω₁ hBase hNum
  have hp : p ∈ Ioc (0:ℝ) 1 := by dsimp [p]; split <;> norm_num
  have hdOrig (k : Bool) : Measurable (dysonPaddedMatrixStarts (n:=n+1) k) := by
    cases k
    · exact (continuous_ascendingGOEEigenvalues _).measurable.comp measurable_snd
    · exact (continuous_ascendingGOEEigenvalues _).measurable.comp measurable_fst
  have hInitial (k : Bool) : Measurable (fun ω : Seed => X₀ k (ω,0)) := by
    have h := (continuous_dysonPaddedAdaptiveStart (center k) outer gap).measurable.comp (hdOrig k)
    change Measurable (fun ω : Seed => κ •
      (fun i => dysonPaddedStart (center k) (dysonPaddedAdaptiveOuter outer
        (dysonPaddedMatrixStarts k ω)) gap (dysonPaddedMatrixStarts k ω) i-0))
    simp only [sub_zero]
    exact (show Measurable (fun _ : Seed => κ) from measurable_const).smul h
  have hd : Measurable d := by
    have hα : Measurable (fun v : Seed × Label => v.2.val) := measurable_subtype_coe.comp measurable_snd
    have hX (k : Bool) := (hInitial k).comp (measurable_fst : Measurable (Prod.fst : Seed × Label → Seed))
    exact (hX false).add (hα.smul ((hX true).sub (hX false)))
  obtain ⟨il,iu,hInner,hBand,Γ,rates,hΓ,hRates,hOrd,hExact⟩ :=
    hFrame hd hp.1.le hp.2 hCut hMiddle ψ (κ*G) (κ*(t₀:ℝ)) S (semicircleDensity 0) hκG hS
      hTime.1 (hSource G (t₀:ℝ) ht₀₂) hTime.2 hEnd hSmooth
  obtain ⟨base,hBaseSet,hBaseP,hData,hTrace,hRigid⟩ := hA8Data R T hT.le hShort
  let rankFail := {ω : Seed × DysonPaddedBrownianSamples n |
    ∃ α ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) S, ∃ i : Fin (2*n+1),
      ∃ hμ : IsProbabilityMeasure (interpolationReferenceMeasure p lo hi (ψ α)
        (affineSpectralPosition (X₀ false ω) (X₀ true ω-X₀ false ω) α)),
      let _ := hμ
      let γ := fun t => classicalSpectralLocation
        (fun x => (freeSpectralMeasureLaw (interpolationReferenceMeasure p lo hi (ψ α)
          (affineSpectralPosition (X₀ false ω) (X₀ true ω-X₀ false ω) α)) t).real (Iic x)) (rank i)
      γ 0 ∈ Icc (q*ψ α lo) (q*ψ α hi) ∧
        M^(ε-1) < |R.normalizedTraceTrack (fun _ => 0) ω α s i-γ s|}
  let traceFail := {ω : Seed × DysonPaddedBrownianSamples n |
    ∃ α ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) S, ∃ E ∈ Icc (q'*ψ α lo) (q'*ψ α hi),
      ∃ η ∈ Icc (M^(σ-1)) (M^kHeight),
      let w := (E:ℂ)+(η:ℂ)*Complex.I
      Wtrace*M^σ/(M*η) < ‖stieltjesVector (R.normalizedTraceTrack (fun _ => 0) ω α s) w-
        freeSpectralMeasureStieltjes
          (interpolationReferenceMeasure p lo hi (ψ α)
            (affineSpectralPosition (X₀ false ω) (X₀ true ω-X₀ false ω) α)) s w‖}
  have hRankFail : QP.real rankFail ≤ M^(-D) := hRigid
  have hTraceFail : QP.real traceFail ≤ M^(-(D+2)) := hTrace
  obtain ⟨good,hGood,hSub,hDisj,_,hPower⟩ :=
    exists_measurable_commonGood_of_ae_restrict QP (bad:=traceFail ∪ rankFail) hBaseSet.nullMeasurableSet
      (Properties:=fun _ => True) (ae_of_all _ (fun _ => trivial))
  have hTail : QP.real goodᶜ ≤ M^(-(D+2))+M^(-(D+2))+M^(-D) :=
    (hPower.trans (add_le_add hBaseP ((measureReal_union_le _ _).trans (add_le_add hTraceFail hRankFail)))).trans_eq
      (by ring)
  refine ⟨il,iu,hInner,hBand,Γ,rates,good,hΓ,hRates,hOrd,hGood,hTail,?_⟩
  intro ω hω α
  let v : Seed × Label := (ω.1,α)
  obtain ⟨hPole,hOrder,hMatch,hCap⟩ := hData ω (hSub hω) α.val α.property
  have hInput : ∀ E ∈ Icc (q*ψ α.val lo) (q*ψ α.val hi), ∀ w : ℂ, 0 < w.im →
      |w.re-E| ≤ Real.sqrt (κ*(t₀:ℝ)) →
      (spectralMeasureStieltjes (μ v) w).im ≤ U ∧
        ‖∫ y, (spectralCauchyKernel w y)^2 ∂(μ v)‖ ≤ B/(κ*(t₀:ℝ)) := by
    intro E hE w hw hW
    have hLo := (hEnd α.val α.property).1
    have hHi := (hEnd α.val α.property).2
    have hqL : q'*ψ α.val lo ≤ q*ψ α.val lo :=
      mul_le_mul_of_nonpos_right hqq'.le (hLo.trans (neg_nonpos.mpr (mul_nonneg ha.le hκG.le)))
    have hqU : q*ψ α.val hi ≤ q'*ψ α.val hi :=
      mul_le_mul_of_nonneg_right hqq'.le ((by positivity : 0 ≤ a*(κ*G)).trans hHi)
    exact ⟨(hPole E ⟨hqL.trans hE.1,hE.2.trans hqU⟩ w hw hW).1,
      (hPole E ⟨hqL.trans hE.1,hE.2.trans hqU⟩ w hw hW).2.1⟩
  obtain ⟨hBulk,hAnchor,hZero,hGrid,hWide,hPaths⟩ := hExact v hOrder hMatch hInput
  let middle := dysonPaddedMiddle n
  have hN : 0 < M := by dsimp [M]; positivity
  have hPos : 0 < r*(κ*G) := mul_pos hr hκG
  have hMiddleMem : middle ∈ Icc il iu := (hBand middle).2 (by
    rw [sub_self,abs_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg hN.le hc.le) hPos.le) (by norm_num))
  have hMass : (μ v).real (Iic 0) = rank middle := by
    have hm := ((hAnchor middle hMiddleMem).2.rankIdentity 0 ⟨le_rfl,hS.le⟩).2
    change (freeSpectralMeasureLaw (μ v) 0).real (Iic (γ v 0 middle)) = rank middle at hm
    have hγ₀ : γ v 0 middle = 0 := hZero
    rwa [hγ₀,freeSpectralMeasureLaw_zero] at hm
  refine ⟨hBulk,hAnchor,hOrder,hMatch,hPole,hMass,hZero,hWide,fun t => hGrid t.val t.property,?_⟩
  intro t
  obtain ⟨hAll,hPair⟩ := hPaths t
  refine ⟨hAll,?_,?_,(hCap t.val t.property).2,hPair⟩
  · intro i hInside
    have hI : (i:ℝ) ∈ Icc (lo:ℝ) (hi:ℝ) := Ioo_subset_Icc_self (hAnchor i hInside).1
    have hMid : (middle:ℝ) ∈ Icc (lo:ℝ) (hi:ℝ) := by
      exact ⟨by exact_mod_cast hMiddle.1,by exact_mod_cast hMiddle.2⟩
    have hF := (hSmooth.chart α.val α.property).2.1 i hI middle hMid
    rw [(hSmooth.center α.val α.property).1,sub_zero] at hF
    have hCL : L*c ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (min_le_left (1/L) (L⁻¹/Real.pi)) hL.le).trans_eq ?_
      field_simp
    have hCore : |ψ α.val i| ≤ r*(κ*G)/8 := calc
      _ ≤ (L/M)*|(i:ℝ)-(middle:ℝ)| := hF
      _ ≤ (L/M)*W := mul_le_mul_of_nonneg_left ((hBand i).mp hInside) (by positivity)
      _ = (L*c)*(r*(κ*G)/8) := by dsimp [W]; field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hCL
    have hE : γ v 0 i ∈ Icc (q*ψ α.val lo) (q*ψ α.val hi) := by
      have hγ₀ : γ v 0 i = ψ α.val i := (hAnchor i hInside).2.start
      rw [hγ₀]
      have hL' := mul_le_mul_of_nonneg_left (hEnd α.val α.property).1 hq.le
      have hU' := mul_le_mul_of_nonneg_left (hEnd α.val α.property).2 hq.le
      have hWidth := mul_le_mul_of_nonneg_right hr₄ hκG.le
      have hn := abs_le.mp hCore
      constructor <;> nlinarith only [hL',hU',hWidth,hn.1,hn.2,hPos]
    have hProjection := congrArg Subtype.val (projIcc_of_mem hInner hInside)
    rw [(hAll i).1,hProjection]
    apply le_of_not_gt
    intro h
    exact (Set.disjoint_left.mp hDisj hω)
      (Or.inr ⟨α.val,α.property,t.val,t.property,i,hProb v,hE,h⟩)
  · intro E hE η hη
    exact le_of_not_gt fun h => (Set.disjoint_left.mp hDisj hω)
      (Or.inl ⟨α.val,α.property,t.val,t.property,E,hE,η,hη,h⟩)


/-- The original measured anchor statement, with its original chart fields. -/
theorem exists_eventually_lsy_padded_originalAnchors
    {δ A σ ε τ q q' D η K ω₀ ω₁ : ℝ} (hδ : 0 < δ) (hA : 1 < A)
    (hε : 0 < ε) (hσ : 0 < σ) (hσe : σ < min (ε/2) (1/4))
    (hτ : 0 < τ) (hq : 0 < q) (hqq' : q < q') (hq' : q' < 1) (hD : 0 ≤ D)
    (hη : 0 < η) (hK : 0 ≤ K) (hω₀ : 0 < ω₀) (hω₀₁ : ω₀ ≤ 1)
    (hω₁ : 0 ≤ ω₁) (hGap : ω₁ ≤ ω₀/2) :
    let Cghost := max (A+3) 5
    ∃ l L B₁ B₂ U B V Wtrace a rCut c H r C : ℝ, ∃ kHeight : ℕ,
      0 < l ∧ 0 < L ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 < U ∧ 0 < B ∧ 0 < V ∧ 0 < Wtrace ∧ 0 < a ∧ 0 < rCut ∧
      0 < c ∧ L*c ≤ 1 ∧ 0 < H ∧ 0 < r ∧ r ≤ 1 ∧ 8*r ≤ a ∧ 4*r ≤ q*a ∧
      ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g : ℝ) (t₀ : ℝ≥0),
        0 < G → G ≤ ((n+1:ℕ):ℝ)^(-δ) → ((n+1:ℕ):ℝ)^(δ-1) ≤ g →
        RegularAt u 0 G g 10 A → ((n+1:ℕ):ℝ)^δ*g ≤ (t₀:ℝ) →
        (t₀:ℝ) ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 → (∀ i j, i ≠ j → symmetricFill u i j = 0) →
        η*((n+1:ℕ):ℝ)^(ω₀-1) ≤ (t₀:ℝ) →
        ∀ (ix iy : Fin (n+1)), iy.val = n/2 → freeClassicalLocation u (t₀:ℝ) ix = 0 →
          freeDensity u t₀ 0 = semicircleDensity 0 →
        let center : Bool → Fin (n+1) := fun b => if b then ix else iy
        let N := ((n+1:ℕ):ℝ)
        let M := ((2*n+1:ℕ):ℝ)
        let κ := dysonPaddedEnergyScale n
        let p := if Even (n+1) then (1:ℝ) else 1/2
        let Seed := UpperEntries (n+1) × UpperEntries (n+1)
        let Label := Icc (0:ℝ) 1
        let P := (gaussianFrom u (t₀:ℝ)).prod (goe (n+1))
        let outer := 2*N^(Cghost+200)
        let gap := N^5
        ∃ lo hi : Fin (2*n+1), ∃ X Y : ℝ → ℝ, ∃ hCut : lo < hi,
          let ψ (a : ℝ) := affineSpectralPosition Y (fun x => X x-Y x) a
          dysonPaddedMiddle n ∈ Icc lo hi ∧ Continuous X ∧ Continuous Y ∧
          (∀ a₀ ∈ Label, ψ a₀ lo ≤ -(a*(κ*G)) ∧ a*(κ*G) ≤ ψ a₀ hi ∧
            ∀ x ∈ Icc (lo:ℝ) (hi:ℝ), |ψ a₀ x| ≤ κ*G/16) ∧
          ∃ hChart : LSYMixedInterpolationChartData lo hi (dysonPaddedMiddle n)
            ψ (κ*(t₀:ℝ)) l L B₁ B₂ (semicircleDensity 0),
          ∀ {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q],
          ∀ R : DysonPaddedPairWindow P Q 1 center outer gap dysonPaddedMatrixStarts,
          ∀ (T : ℝ) (hT : 0 < T), T ≤ N^(-τ)*(t₀:ℝ) → T ≤ K*N^(ω₁-1) →
            let S := κ*T
            let J := Icc (0:ℝ) S
            let X₀ := DysonPaddedPairWindow.normalizedStartPair
              (center:=center) (outer:=outer) (gap:=gap) (d:=dysonPaddedMatrixStarts) (fun _ => 0)
            let d (v : Seed × Label) :=
              affineSpectralPosition (X₀ false (v.1,0)) (X₀ true (v.1,0)-X₀ false (v.1,0)) v.2.val
            let μ (v : Seed × Label) := interpolationReferenceMeasure p lo hi (ψ v.2.val) (d v)
            let hProb (v : Seed × Label) : IsProbabilityMeasure (μ v) :=
              isProbabilityMeasure_interpolationReferenceMeasure
                (by dsimp [p]; split <;> norm_num) (by dsimp [p]; split <;> norm_num) hCut
                (hChart.jointContinuous.comp (continuous_const.prodMk continuous_id)).measurable (d v)
            let rank (i : Fin (2*n+1)) := ((i:ℝ)+p)/M
            let γ (v : Seed × Label) (s : ℝ) (i : Fin (2*n+1)) := classicalSpectralLocation (fun x => (freeSpectralMeasureLaw (μ v) s).real (Iic x)) (rank i)
            let W := M*c*(r*(κ*G))/8
            ∃ il iu : Fin (2*n+1), ∃ hInner : il ≤ iu,
              (∀ i, i ∈ Icc il iu ↔ |(i:ℝ)-(dysonPaddedMiddle n:ℝ)| ≤ W) ∧
              ∃ Γ rates : Seed × Label → Fin (2*n+1) → C(J,ℝ),
              ∃ good : Set (Seed × DysonPaddedBrownianSamples n),
                Measurable Γ ∧ Measurable rates ∧ (∀ v t, Monotone (fun i => Γ v i t)) ∧
                MeasurableSet good ∧ (P.prod Q).real goodᶜ ≤ M^(-(D+2))+M^(-(D+2))+M^(-D) ∧
                ∀ ω ∈ good, ∀ a₀ : Label,
                  let v := (ω.1,a₀)
                  CanonicalMixedBulkWindow (μ v) 0 (r*(κ*G)) S (κ*(t₀:ℝ)) c H (3/4) U B (semicircleDensity 0) ∧
                  (∀ i ∈ Icc il iu, (i:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ) ∧
                    CanonicalMixedInnerAnchorData (μ v) 0 (r*(κ*G)) S (rank i) (ψ a₀.val i)) ∧
                  Monotone (d v) ∧ (∀ i ∈ Icc lo hi, |d v i-ψ a₀.val i| ≤ M^(σ/2-1)) ∧
                  lsyPaddedLocalPoleBounds (μ v) (Icc (q'*ψ a₀.val lo) (q'*ψ a₀.val hi))
                    (κ*(t₀:ℝ)) (rCut*(κ*G)) L U B V ∧
                  (μ v).real (Iic 0) = rank (dysonPaddedMiddle n) ∧
                  γ v 0 (dysonPaddedMiddle n) = 0 ∧ M^(ω₀/2) ≤ W ∧
                  (∀ t : J, ∀ i : Fin (2*n+1), |(i:ℝ)-(dysonPaddedMiddle n:ℝ)| ≤ M^(ω₀/2) →
                    |γ v t.val i-γ v t.val (dysonPaddedMiddle n)-(((i:ℝ)-(dysonPaddedMiddle n:ℝ))/M)/
                      semicircleDensity 0| ≤ C/M) ∧
                  ∀ t : J,
                    (∀ i, Γ v i t = γ v t.val (projIcc il iu hInner i).val ∧
                      (0 < t.val → rates v i t = (freeSpectralMeasureStieltjes (μ v) t.val (Γ v i t:ℂ)).re) ∧
                      HasDerivWithinAt (fun s => Γ v i (projIcc 0 S (mul_nonneg (dysonPaddedEnergyScale_pos n).le hT.le) s))
                        (-(rates v i t)) J t.val) ∧
                    (∀ i ∈ Icc il iu, |R.normalizedTraceTrack (fun _ => 0) ω a₀.val t.val i-Γ v i t| ≤ M^(ε-1)) ∧
                    (∀ E ∈ Icc (q'*ψ a₀.val lo) (q'*ψ a₀.val hi), ∀ η ∈ Icc (M^(σ-1)) (M^kHeight),
                      let w := (E:ℂ)+(η:ℂ)*Complex.I
                      ‖stieltjesVector (R.normalizedTraceTrack (fun _ => 0) ω a₀.val t.val) w-
                        freeSpectralMeasureStieltjes (μ v) t.val w‖ ≤ Wtrace*M^σ/(M*η)) ∧
                    (∀ i, |R.normalizedTraceTrack (fun _ => 0) ω a₀.val t.val i| ≤ M^(Cghost+203)) ∧
                    ∀ i j, HasDerivWithinAt
                      (fun s => Γ v j (projIcc 0 S (mul_nonneg (dysonPaddedEnergyScale_pos n).le hT.le) s)-Γ v i (projIcc 0 S (mul_nonneg (dysonPaddedEnergyScale_pos n).le hT.le) s))
                      (rates v i t-rates v j t) J t.val ∧
                      (i ≤ j →
                      let r₀ := rank (projIcc il iu hInner i).val
                      let r₁ := rank (projIcc il iu hInner j).val
                      (r₁-r₀)/H ≤ Γ v j t-Γ v i t ∧ Γ v j t-Γ v i t ≤ (r₁-r₀)/c) ∧
                      |rates v j t-rates v i t| ≤ (B/((3/4)*(κ*(t₀:ℝ))))*|Γ v j t-Γ v i t| := by
  intro Cghost
  obtain ⟨l,L,B₁,B₂,U,B,V,Wtrace,a,rCut,c,H,r,C,kHeight,
      hl,hL,hB₁,hB₂,hU,hB,hV,hWtrace,ha,hrCut,hc,hLc,hH,hr,hr₁,hr₈,hr₄,hAll⟩ :=
    exists_eventually_lsy_padded_originalAnchors_and_nativeChart hδ hA hε hσ hσe hτ hq hqq' hq' hD hη hK hω₀ hω₀₁ hω₁ hGap
  refine ⟨l,L,B₁,B₂,U,B,V,Wtrace,a,rCut,c,H,r,C,kHeight,
    hl,hL,hB₁,hB₂,hU,hB,hV,hWtrace,ha,hrCut,hc,hLc,hH,hr,hr₁,hr₈,hr₄,hAll.mono ?_⟩
  intro n hn u G g t₀ hG hGδ hg hReg ht₀₁ ht₀₂ hDiag hη' ix iy hIy hCenter hDensity
    center N M κ p Seed Label P outer gap
  obtain ⟨lo,hi,X,Y,hCut,hMid,hX,hY,hEnd,_,hChart,hActual⟩ :=
    hn u G g t₀ hG hGδ hg hReg ht₀₁ ht₀₂ hDiag hη' ix iy hIy hCenter hDensity
  exact ⟨lo,hi,X,Y,hCut,hMid,hX,hY,hEnd,hChart,hActual⟩

end LevyProbe
