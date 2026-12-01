module

public import Gaussian.LSYAuxiliaryGOEActualRigidity
public import Gaussian.LSYAuxiliaryGOEScales
public import Gaussian.LSYStartWideAnchorFrame
public import Gaussian.DysonPaddedReferenceClocks
public import Gaussian.CommonRestrictedGoodEvent

/-! The actual auxiliary pair has the required measured wide canonical anchors.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The measured wide frame on the original auxiliary GOE pair. -/
def LSYAuxiliaryGOEActualAnchors (δ σ ε q D ω₀ ω₁ : ℝ) : Prop :=
    let c₀ := 1/(2*Real.pi)
    let C₀ := 1/Real.pi
    let a := c₀/(32*C₀)
    let l := 1/C₀
    let L := 1/c₀
    let B₁ := 1/c₀^3
    let B₂ := (3+C₀)/c₀^5
    let q' := (q+1)/2
    let q'' := (q'+1)/2
    let rCut := min (1/4 : ℝ) ((1-q'')*a/4)
    let r := min (1/16 : ℝ) (min (a/8) (q*a/4))
    let c := min (1/L) (L⁻¹/Real.pi)
    let kHeight : ℕ := 212
    ∃ U B V Wtrace H C : ℝ, 0 < U ∧ 0 < B ∧ 0 < V ∧ 0 < Wtrace ∧
      0 < a ∧ 0 < l ∧ 0 < L ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 < c ∧ L*c ≤ 1 ∧
      0 < H ∧ 0 < r ∧ r ≤ 1 ∧ 8*r ≤ a ∧ 4*r ≤ q*a ∧
      ∀ᶠ n : ℕ in atTop,
        let N := ((n+1:ℕ):ℝ)
        let M := ((2*n+1:ℕ):ℝ)
        let κ := dysonPaddedEnergyScale n
        let G := N^(-δ)
        let t₀ := N^(ω₀-1)
        let T := 9*M^(ω₁-1)/κ
        let S := κ*T
        let J := Icc (0:ℝ) S
        let i₀ : Fin (n+1) := ⟨n/2,by omega⟩
        let p := if Even (n+1) then (1:ℝ) else 1/2
        let Seed := UpperEntries (n+1) × UpperEntries (n+1)
        let Label := Icc (0:ℝ) 1
        let P := (goe (n+1)).prod (goe (n+1))
        let outer := 2*N^(205:ℝ)
        let gap := N^5
        ∃ hT : 0 < T, ∃ k : ℕ, ∃ lo₀ hi₀ : Fin (n+1), ∃ f : ℝ → ℝ,
        ∃ Q : Measure (DysonPaddedBrownianSamples n), ∃ _hQ : IsProbabilityMeasure Q,
        ∃ R : DysonPaddedPairWindow P Q 1 (fun _ => i₀) outer gap dysonPaddedMatrixStarts,
          let lo := dysonPaddedRank i₀ lo₀
          let hi := dysonPaddedRank i₀ hi₀
          let F := dysonPaddedLabel i₀ f
          let ψ : ℝ → ℝ → ℝ := fun _ => F
          dysonPaddedMiddle n ∈ Ioo lo hi ∧ 0 < G ∧ 0 < t₀ ∧ T ≤ 1/4 ∧ T ≤ N^(-((ω₀-ω₁)/2))*t₀ ∧
          t₀ ≤ N^(-δ)*G^2 ∧ N^δ*N^(δ-1) ≤ t₀ ∧ S = 9*M^(ω₁-1) ∧
          ((1/2)*M^(ω₀-1) ≤ κ*t₀) ∧ (κ*t₀ ≤ M^(-(δ/4))*(κ*G)^2) ∧
          (lo:ℝ) = (dysonPaddedMiddle n:ℝ)-(k:ℝ) ∧ (hi:ℝ) = (dysonPaddedMiddle n:ℝ)+(k:ℝ) ∧
          c₀*N*G/32 ≤ (k:ℝ) ∧ (k:ℝ) ≤ c₀*N*G/16 ∧ Continuous f ∧
          (∀ x ∈ Icc (lo₀:ℝ) (hi₀:ℝ), |f x| ≤ G/16 ∧ semicircleCumulativeMass (f x) = (x+p)/N) ∧
          F (lo:ℝ) ≤ -(a*(κ*G)) ∧ a*(κ*G) ≤ F (hi:ℝ) ∧
          ∃ hCut : lo < hi, ∃ hChart : LSYMixedInterpolationChartData lo hi (dysonPaddedMiddle n)
            ψ (κ*t₀) l L B₁ B₂ (semicircleDensity 0),
            let X₀ := DysonPaddedPairWindow.normalizedStartPair
              (center:=fun _ => i₀) (outer:=outer) (gap:=gap) (d:=dysonPaddedMatrixStarts) (fun _ => 0)
            let d (v : Seed × Label) := affineSpectralPosition (X₀ false (v.1,0))
              (X₀ true (v.1,0)-X₀ false (v.1,0)) v.2.val
            let μ (v : Seed × Label) := interpolationReferenceMeasure p lo hi F (d v)
            ∃ hProb : ∀ v : Seed × Label, IsProbabilityMeasure (μ v),
            let rank (i : Fin (2*n+1)) := ((i:ℝ)+p)/M
            let γ (v : Seed × Label) (s : ℝ) (i : Fin (2*n+1)) :=
              let _ : IsProbabilityMeasure (μ v) := hProb v
              classicalSpectralLocation (fun x => (freeSpectralMeasureLaw (μ v) s).real (Iic x)) (rank i)
            let W := M*c*(r*(κ*G))/8
            ∃ il iu : Fin (2*n+1), ∃ hInner : il ≤ iu,
              (∀ i, i ∈ Icc il iu ↔ |(i:ℝ)-(dysonPaddedMiddle n:ℝ)| ≤ W) ∧
              ∃ Γ rates : Seed × Label → Fin (2*n+1) → C(J,ℝ),
              ∃ good : Set (Seed × DysonPaddedBrownianSamples n),
                Measurable Γ ∧ Measurable rates ∧ (∀ v t, Monotone (fun i => Γ v i t)) ∧
                MeasurableSet good ∧ (P.prod Q).real goodᶜ ≤ M^(-(D+2))+M^(-(D+2))+M^(-D) ∧
                ∀ ω ∈ good,
                (∀ b : Bool, StrictMono (dysonPaddedMatrixStarts b ω.1) ∧
                  (∀ j, |dysonPaddedMatrixStarts b ω.1 j| ≤ N^2+1) ∧ ∀ i, |X₀ b ω i| ≤ 4*M^(205:ℝ)) ∧
                ∀ a₀ : Label,
                  let v := (ω.1,a₀)
                  let _ : IsProbabilityMeasure (μ v) := hProb v
                  CanonicalMixedBulkWindow (μ v) 0 (r*(κ*G)) S (κ*t₀) c H (3/4) U B (semicircleDensity 0) ∧
                  (∀ i ∈ Icc il iu, (i:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ) ∧
                    CanonicalMixedInnerAnchorData (μ v) 0 (r*(κ*G)) S (rank i) (ψ a₀.val i)) ∧
                  Monotone (d v) ∧ (∀ i ∈ Icc lo hi, |d v i-ψ a₀.val i| ≤ M^(σ/2-1)) ∧
                  (∀ E ∈ Icc (q''*ψ a₀.val lo) (q''*ψ a₀.val hi), ∀ z : ℂ,
                    0 < z.im → |z.re-E| ≤ Real.sqrt (κ*t₀) → (spectralMeasureStieltjes (μ v) z).im ≤ U ∧
                    ‖∫ x, (spectralCauchyKernel z x)^2 ∂(μ v)‖ ≤ B/(κ*t₀) ∧
                    (∀ u ∈ Ioc (0:ℝ) (rCut*(κ*G)), (2/L)*u ≤ (μ v).real (Icc (z.re-u) (z.re+u))) ∧
                    (z.im ≤ 11 → V ≤ (spectralMeasureStieltjes (μ v) z).im)) ∧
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
                    (∀ i, |R.normalizedTraceTrack (fun _ => 0) ω a₀.val t.val i| ≤ M^(208:ℝ)) ∧
                    ∀ i j, HasDerivWithinAt
                      (fun s => Γ v j (projIcc 0 S (mul_nonneg (dysonPaddedEnergyScale_pos n).le hT.le) s)-Γ v i (projIcc 0 S (mul_nonneg (dysonPaddedEnergyScale_pos n).le hT.le) s))
                      (rates v i t-rates v j t) J t.val ∧
                      (i ≤ j →
                      let r₀ := rank (projIcc il iu hInner i).val
                      let r₁ := rank (projIcc il iu hInner j).val
                      (r₁-r₀)/H ≤ Γ v j t-Γ v i t ∧ Γ v j t-Γ v i t ≤ (r₁-r₀)/c) ∧
                      |rates v j t-rates v i t| ≤ (B/((3/4)*(κ*t₀)))*|Γ v j t-Γ v i t|

set_option maxHeartbeats 1200000 in
/-- The same independent GOE pair, with the exact shared observation
clock, has the full measured A.7/A.8 canonical rank and rate paths on one
common Borel event. The chart and rates remain functions of the two initial
matrices before the future shared Brownian sample is adjoined. -/
theorem exists_eventually_lsy_auxiliaryGOE_actualAnchors
    {δ σ ε q D ω₀ ω₁ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hσ : 0 < σ) (hσe : σ < min (ε/2) (1/4))
    (hq : 0 < q) (hq₁ : q < 1) (hD : 0 ≤ D) (hω₁ : 0 < ω₁) (hω₀ : ω₀ < 1)
    (hωGap : ω₁ < ω₀/2) (hLow : 2*δ ≤ ω₀) (hUp : 3*δ ≤ 1-ω₀) (hE : σ/2+δ < 1) :
    LSYAuxiliaryGOEActualAnchors δ σ ε q D ω₀ ω₁ := by
  unfold LSYAuxiliaryGOEActualAnchors
  intro c₀ C₀ a l L B₁ B₂ q' q'' rCut r c kHeight
  have hω₀pos : 0 < ω₀ := by linarith only [hω₁,hωGap]
  have hω₁₀ : ω₁ < ω₀ := by linarith only [hω₁,hωGap]
  let τ := (ω₀-ω₁)/2
  have hτ : 0 < τ := half_pos (sub_pos.mpr hω₁₀)
  have hσ₁ := hσe.trans_le (min_le_right _ _)
  have hβ : σ/2 < 1/2 := (half_lt_self hσ).trans (hσ₁.trans (by norm_num))
  have hl : 0 < l := by unfold l C₀; positivity
  have hL : 0 < L := by unfold L c₀; positivity
  have ha : 0 < a := by unfold a c₀ C₀; positivity
  have hB₁ : 0 ≤ B₁ := by unfold B₁ c₀; positivity
  have hB₂ : 0 ≤ B₂ := by unfold B₂ c₀ C₀; positivity
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hLc : L*c ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (min_le_left (1/L) (L⁻¹/Real.pi)) hL.le).trans_eq ?_
    field_simp
  have hr : 0 < r := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hr₁ : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hr₈ : 8*r ≤ a := by
    have h := (min_le_right (1/16:ℝ) (min (a/8) (q*a/4))).trans (min_le_left _ _)
    linarith only [h]
  have hr₄ : 4*r ≤ q*a := by
    have h := (min_le_right (1/16:ℝ) (min (a/8) (q*a/4))).trans (min_le_right _ _)
    linarith only [h]
  obtain ⟨Wtrace,U,B,V,hWtrace,hU,hB,hV,hRigidity⟩ := exists_eventually_lsy_auxiliaryGOE_actualRigidity
    hδ hε hσ hσe hτ hq hq₁ hD
  let H := max (1/l) (U/Real.pi)
  let C := (max (B₁/l^3) (B/((3/4:ℝ)*Real.pi))/c^3+(H*B/(3/4:ℝ))/c^2*9)/(1/2:ℝ)
  have hH : 0 < H := (by positivity : 0 < 1/l).trans_le (le_max_left _ _)
  have hFrame := eventually_lsy_startWideAnchorFrame_of_poles (B₂:=B₂) (β:=σ/2)
    (δ:=δ/4) (τ:=1/2) (κ:=r) (K:=9) (ω₀:=ω₀) (ω₁:=ω₁)
    (by positivity) hl hL hB₁ hU.le hB.le hr hr₁ hr₈ hq hr₄ (by norm_num) (by norm_num) hβ hω₀pos hωGap.le
  have hMTop : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with n hn
    omega
  refine ⟨U,B,V,Wtrace,H,C,hU,hB,hV,hWtrace,ha,hl,hL,hB₁,hB₂,hc,hLc,hH,hr,hr₁,hr₈,hr₄,?_⟩
  filter_upwards [hRigidity,hMTop.eventually hFrame,eventually_dysonPadded_referenceClock_upper hδ,
    eventually_lsy_auxiliaryGOE_scales hδ hω₁ hω₁₀ hω₀ hLow hUp hE] with n hRigidity hFrame hSource hScales
  intro N M κ G t₀ T S J i₀ p Seed Label P outer gap
  let g := N^(δ-1)
  obtain ⟨hG,htL,htU,hδG,hBase,hT,hShort,hTQuarter,hSClock⟩ := hScales
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  have hκG : 0 < κ*G := mul_pos hκ hG
  have hS : 0 < S := mul_pos hκ hT
  have ht₀ : 0 < t₀ := by unfold t₀; positivity
  obtain ⟨k,lo₀,hi₀,f,Q,hQ,R,base,hLo,hHi,hLoEq,hHiEq,hk,hK,hf,hRank,hFL,hFR,hSmooth,
    hBaseSet,hBaseP,hData,hTrace,hRigid⟩ :=
      hRigidity G g t₀ T hG le_rfl le_rfl htL htU hδG hT.le hShort
  let _ := hQ
  let lo := dysonPaddedRank i₀ lo₀
  let hi := dysonPaddedRank i₀ hi₀
  let F := dysonPaddedLabel i₀ f
  let ψ : ℝ → ℝ → ℝ := fun _ => F
  have hCut : lo < hi := hLo.trans hHi
  have hMiddle : dysonPaddedMiddle n ∈ Icc lo hi := ⟨hLo.le,hHi.le⟩
  have hSourceP := hSource G t₀ htU
  refine ⟨hT,k,lo₀,hi₀,f,Q,hQ,R,⟨hLo,hHi⟩,hG,ht₀,hTQuarter,hShort,htU,htL,hSClock,hBase,hSourceP,
    hLoEq,hHiEq,hk,hK,hf,hRank,hFL,hFR,hCut,hSmooth,?_⟩
  intro X₀ d μ
  have hp : p ∈ Ioc (0:ℝ) 1 := by dsimp [p]; split <;> norm_num
  refine ⟨fun v => isProbabilityMeasure_interpolationReferenceMeasure hp.1.le hp.2 hCut
    ((hSmooth.jointContinuous.comp ((continuous_const : Continuous (fun _ : ℝ => (0:ℝ))).prodMk continuous_id)).measurable) _, ?_⟩
  intro rank γ W
  have hProb (v : Seed × Label) : IsProbabilityMeasure (μ v) :=
    isProbabilityMeasure_interpolationReferenceMeasure hp.1.le hp.2 hCut
      ((hSmooth.jointContinuous.comp ((continuous_const : Continuous (fun _ : ℝ => (0:ℝ))).prodMk continuous_id)).measurable) _
  let QP := P.prod Q
  have hdOrig (k : Bool) : Measurable (dysonPaddedMatrixStarts (n:=n+1) k) := by
    cases k
    · exact (continuous_ascendingGOEEigenvalues _).measurable.comp measurable_snd
    · exact (continuous_ascendingGOEEigenvalues _).measurable.comp measurable_fst
  have hInitial (k : Bool) : Measurable (fun ω : Seed => X₀ k (ω,0)) := by
    have h := (continuous_dysonPaddedAdaptiveStart i₀ outer gap).measurable.comp (hdOrig k)
    change Measurable (fun ω : Seed => κ •
      (fun i => dysonPaddedStart i₀ (dysonPaddedAdaptiveOuter outer
        (dysonPaddedMatrixStarts k ω)) gap (dysonPaddedMatrixStarts k ω) i-0))
    simp only [sub_zero]
    exact (show Measurable (fun _ : Seed => κ) from measurable_const).smul h
  have hd : Measurable d := by
    have hα : Measurable (fun v : Seed × Label => v.2.val) := measurable_subtype_coe.comp measurable_snd
    have hX (k : Bool) := (hInitial k).comp (measurable_fst : Measurable (Prod.fst : Seed × Label → Seed))
    exact (hX false).add (hα.smul ((hX true).sub (hX false)))
  have hEnd (α : ℝ) (_ : α ∈ Icc (0:ℝ) 1) : ψ α lo ≤ -(a*(κ*G)) ∧ a*(κ*G) ≤ ψ α hi := ⟨hFL,hFR⟩
  obtain ⟨il,iu,hInner,hBand,Γ,rates,hΓ,hRates,hOrd,hExact⟩ :=
    hFrame hd hp.1.le hp.2 hCut hMiddle ψ (κ*G) (κ*t₀) S (semicircleDensity 0) hκG hS
      hBase hSourceP hSClock.le hEnd hSmooth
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
  intro ω hω
  have hRow := hData ω (hSub hω)
  refine ⟨hRow.1,?_⟩
  intro α
  let v : Seed × Label := (ω.1,α)
  obtain ⟨hOrder,hMatch,hCap,hPole⟩ := hRow.2 α.val α.property
  have hInput : ∀ E ∈ Icc (q*ψ α.val lo) (q*ψ α.val hi), ∀ w : ℂ, 0 < w.im →
      |w.re-E| ≤ Real.sqrt (κ*t₀) →
      (spectralMeasureStieltjes (μ v) w).im ≤ U ∧
        ‖∫ y, (spectralCauchyKernel w y)^2 ∂(μ v)‖ ≤ B/(κ*t₀) := by
    intro E hE w hw hW
    have hLo := (hEnd α.val α.property).1
    have hHi := (hEnd α.val α.property).2
    have hqL : q''*ψ α.val lo ≤ q*ψ α.val lo :=
      mul_le_mul_of_nonpos_right (by unfold q'' q'; linarith only [hq₁]) (hLo.trans (neg_nonpos.mpr (mul_nonneg ha.le hκG.le)))
    have hqU : q*ψ α.val hi ≤ q''*ψ α.val hi :=
      mul_le_mul_of_nonneg_right (by unfold q'' q'; linarith only [hq₁]) ((by positivity : 0 ≤ a*(κ*G)).trans hHi)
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


end LevyProbe
