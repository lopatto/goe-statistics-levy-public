module

public import Gaussian.LSYAuxiliaryGOEActualAnchors
public import Gaussian.LSYAuxiliaryGOEAnchorMask
public import Gaussian.LSYAuxiliaryGOEExactSlopes
public import Gaussian.LSYAuxiliaryGOECenterComparison
public import Gaussian.DysonPaddedObservedShortenedFlow
public import Gaussian.ShortRangeObservedSelectedForces
public import Gaussian.ShortRangeNativeOmissionRate
public import Gaussian.LSYPaddedSelectedAlphaCoupling
public import Gaussian.LSYPaddedObservedChart

/-! The auxiliary centered parabolic comparison on its literal two-GOE carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal unitInterval BigOperators

namespace LevyProbe

/-- The same literal auxiliary pair carries the normalized comparison,
its measured full classical centers, and the initial two-GOE chart. -/
def LSYAuxiliaryGOEParabolic (ω₀ ω₁ D : ℝ) : Prop :=
  let e := (ω₀/2-ω₁)/2
  let δ := min (ω₀/8) ((1-ω₀)/8)
  let εa := min (ω₁/120) ((ω₀/2-ω₁)/64)
  let ωℓ := ω₁+3*εa
  let ωA := (ωℓ+ω₀/2)/2
  let η := min εa (ωA-ωℓ)/256
  let ξ := η/2
  let εcut := εa/2
  let εb := εa/4
  let tracePower := min (ξ/4) e
  let c₀ := 1/(2*Real.pi)
  let C₀ := 1/Real.pi
  let a := c₀/(32*C₀)
  let B₁ := 1/c₀^3
  let B₂ := (3+C₀)/c₀^5
  ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    let N := ((n+1:ℕ):ℝ)
    let M := ((2*n+1:ℕ):ℝ)
    let κ := dysonPaddedEnergyScale n
    let t₀ := N^(ω₀-1)
    let G := N^(-δ)
    let t₁ := M^(ω₁-1)
    let T := 9*t₁/κ
    let S := κ*T
    let hS : S = 9*t₁ := by
      change κ*(9*t₁/κ) = 9*t₁
      rw [← mul_div_assoc,mul_comm κ (9*t₁),mul_div_cancel_right₀ _ (dysonPaddedEnergyScale_pos n).ne']
    let hEnd : t₁ ∈ Icc (0:ℝ) S := ⟨by positivity,by rw [hS]; linarith only [show 0 ≤ t₁ by positivity]⟩
    let I₀ := Icc (0:ℝ) S
    let origin := dysonPaddedMiddle n
    let i₀ : Fin (n+1) := ⟨n/2,by omega⟩
    let p := if Even (n+1) then (1:ℝ) else 1/2
    let ρ := (semicircleDensity 0).toNNReal
    let cutoff := (M^ωℓ*(M*(ρ:ℝ))⁻¹).toNNReal
    let near := shortRangeIndexBlock origin ⌊M^(ω₁+εcut)⌋₊
    let Q₀ (i j : Fin (2*n+1)) := M⁻¹*truncatedCauchyLabelDensity t₁.toNNReal ρ cutoff (((i:ℝ)-(j:ℝ))/M)
    let Seed := UpperEntries (n+1) × UpperEntries (n+1)
    let Ω := Seed × DysonPaddedBrownianSamples n
    let P := (goe (n+1)).prod (goe (n+1))
    let outer := 2*N^(205:ℝ)
    let gap := N^5
    ∃ Q : Measure (DysonPaddedBrownianSamples n), ∃ _hQ : IsProbabilityMeasure Q,
    ∃ R : DysonPaddedPairWindow P Q 1 (fun _ => i₀) outer gap dysonPaddedMatrixStarts,
    ∃ lo₀ hi₀ : Fin (n+1), ∃ f : ℝ → ℝ, ∃ good : Set Ω,
    ∃ Γ : Seed × I → Fin (2*n+1) → C(I₀,ℝ),
      let lo := dysonPaddedRank i₀ lo₀
      let hi := dysonPaddedRank i₀ hi₀
      let F := dysonPaddedLabel i₀ f
      let X₀ := DysonPaddedPairWindow.normalizedStartPair
        (center:=fun _ => i₀) (outer:=outer) (gap:=gap) (d:=dysonPaddedMatrixStarts) (fun _ => 0)
      let X (w : Ω) (b : Bool) (s : ℝ) := R.normalizedTraceTrack (fun _ => 0) w (dysonPaddedEndpointLabel b).val s
      lo < origin ∧ origin < hi ∧ Continuous f ∧ Measurable Γ ∧ MeasurableSet good ∧
      (1/2)*M^(ω₀-1) ≤ κ*t₀ ∧ T ≤ 1/4 ∧
      F lo ≤ -(a*(κ*G)) ∧ a*(κ*G) ≤ F hi ∧
      LSYMixedInterpolationChartData lo hi origin (fun _ => F) (κ*t₀) (1/C₀) (1/c₀) B₁ B₂ (semicircleDensity 0) ∧
      ⌊M^(ω₁+εcut)⌋₊ ≤ origin.val ∧ origin.val+⌊M^(ω₁+εcut)⌋₊ < 2*n+1 ∧
      (∀ j ∈ near, (j:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ)) ∧
      (P.prod Q).real goodᶜ ≤ M^(-(D+2)) ∧
      (∀ x ∈ Icc (lo₀:ℝ) (hi₀:ℝ), |f x| ≤ G/16 ∧ semicircleCumulativeMass (f x) = (x+p)/N) ∧
      (∀ w ∈ good,
        ∀ b : Bool, StrictMono (dysonPaddedMatrixStarts b w.1) ∧
          (∀ j, |dysonPaddedMatrixStarts b w.1 j| ≤ N^2+1) ∧
          Monotone (X₀ b w) ∧ (∀ j ∈ Icc lo hi, |X₀ b w j-F j| ≤ M^(tracePower/2-1)) ∧
          ∀ t : I₀, ∀ i : Fin (2*n+1), |(i:ℝ)-(origin:ℝ)| ≤ M^(ω₀/2) →
            |X w b t.val i-Γ (w.1,dysonPaddedEndpointLabel b) i t| ≤ M^(ξ-1) ∧
            |Γ (w.1,dysonPaddedEndpointLabel b) i t-Γ (w.1,dysonPaddedEndpointLabel b) origin t-
              (((i:ℝ)-(origin:ℝ))/M)/semicircleDensity 0| ≤ C/M) ∧
      (P.prod Q).real {w | w ∈ good ∧ ∃ b : Bool, ∃ t : I₀,
        C*M^(e+ω₁-1-ω₀/2) < |Γ (w.1,dysonPaddedEndpointLabel b) origin t|} ≤ M^(-(D+2)) ∧
      (P.prod Q).real {w | w ∈ good ∧ ∃ i : Fin (2*n+1), Nat.dist i.val origin.val ≤ ⌊M^(ω₁+εb)⌋₊ ∧
        M^(-1-c) < |(X w true t₁ i-Γ (w.1,1) origin ⟨t₁,hEnd⟩)-
          (X w false t₁ i-Γ (w.1,0) origin ⟨t₁,hEnd⟩)-
          ∑ j ∈ near, Q₀ i j*(X₀ true w j-X₀ false w j)|} ≤ M^(-(D+2))

set_option maxHeartbeats 1800000 in
/-- Independent native GOE starts and the normalized padded driver yield the
source auxiliary centered comparison at the exact clock. The actual full
normalized pair, source chart, and all canonical center paths are retained. -/
theorem exists_eventually_lsy_auxiliaryGOE_parabolic {ω₀ ω₁ D : ℝ}
    (hω₀ : ω₀ < 1) (hω₁ : 0 < ω₁) (hSep : ω₁ < ω₀/2) (hD : 0 ≤ D) :
    LSYAuxiliaryGOEParabolic ω₀ ω₁ D := by
  unfold LSYAuxiliaryGOEParabolic
  intro e δ εa ωℓ ωA η ξ εcut εb tracePower c₀ C₀ a B₁ B₂
  let ωW := (ωA+ω₀/2)/2
  let ωref := ω₀-(ω₀/2-ω₁)/4
  let q := (1/2:ℝ)
  let qmask := (1/4:ℝ)
  let l := 1/C₀
  let L := 1/c₀
  let r := min (1/16:ℝ) (min (a/8) (q*a/4))
  let c := min (1/L) (L⁻¹/Real.pi)
  let Dframe := D+230
  let A := (209:ℝ)
  obtain ⟨hεa,hεa₁,hℓ,hℓA,hAW,hW₀,hA₁,hη,hξ,hξη,hξ₄,hξℓ,hCore,hεb,hCut,hηCut,
    hξCut,hEntry,hNear,hNearA,hRef₀,hRef,hTime,hHeight₁,hHeight₂⟩ :=
    lsy_native_strict_endpoint_powers hω₀.le hω₁ hSep
  change 0 < εa at hεa
  change εa ≤ ω₁/60 at hεa₁
  change ω₁ < ωℓ at hℓ
  change ωℓ < ωA at hℓA
  change ωA < ωW at hAW
  change ωW < ω₀/2 at hW₀
  change ωA < 1 at hA₁
  change 0 < η at hη
  change 0 < ξ at hξ
  change ξ < η at hξη
  change ξ < 1/4 at hξ₄
  change ξ < ωℓ at hξℓ
  change 2*max ξ ωA < ω₀ at hCore
  change ω₁+εcut < ωA-εa/2 at hNearA
  change 0 < ωref at hRef₀
  change ωref < ω₀ at hRef
  change ω₁+ωA+ξ < ωref at hTime
  change ω₁+ξ < ωℓ at hHeight₁
  change ω₁+ξ < (1+ωref)/4 at hHeight₂
  have hω₀₀ : 0 < ω₀ := by linarith only [hω₁,hSep]
  have hδ : 0 < δ := lt_min (by positivity) (div_pos (sub_pos.mpr hω₀) (by norm_num))
  have he : 0 < e := half_pos (sub_pos.mpr hSep)
  have hSigma : 0 < tracePower := lt_min (by positivity) he
  have hSigmaξ : tracePower < min (ξ/2) (1/4) := by
    refine lt_min ((min_le_left _ _).trans_lt ?_) ((min_le_left _ _).trans_lt ?_)
    · linarith only [hξ]
    · linarith only [hξ₄]
  have hSigmae : tracePower ≤ e := min_le_right _ _
  have hSigmaω : tracePower < ω₀/2 := hSigmae.trans_lt (by dsimp [e]; linarith only [hSep,hω₁])
  have hSigmaξ' : tracePower ≤ ξ := (hSigmaξ.trans_le (min_le_left _ _)).le.trans (half_le_self hξ.le)
  have hLow : 2*δ ≤ ω₀ := by have h := min_le_left (ω₀/8) ((1-ω₀)/8); dsimp [δ]; linarith only [h,hω₀₀]
  have hUp : 3*δ ≤ 1-ω₀ := by have h := min_le_right (ω₀/8) ((1-ω₀)/8); dsimp [δ]; linarith only [h,hω₀]
  have hωδ : ω₀/2+δ < 1 := by linarith only [hUp,hω₀]
  have hE : tracePower/2+δ < 1 := by linarith only [hSigmaω,hω₀₀,hωδ]
  have hDf : 0 ≤ Dframe := by dsimp [Dframe]; positivity
  have hAnchor := exists_eventually_lsy_auxiliaryGOE_actualAnchors hδ hξ hSigma hSigmaξ
    (show 0 < q by norm_num [q]) (show q < 1 by norm_num [q]) hDf hω₁ hω₀ hSep hLow hUp hE
  unfold LSYAuxiliaryGOEActualAnchors at hAnchor
  obtain ⟨U,B,V,Wtrace,H,Cgrid,hU,hB,hV,hWtrace,ha,hl,hL,hB₁,hB₂,hc,hLc,hH,hr,hr₁,hr₈,hr₄,hAnchor⟩ := hAnchor
  let Cgap := max 1 H
  let C := max (8*Cgap) (max (U+1) (max H (1/c)))
  let Atrace := max (C+1) Wtrace
  have hCgap₁ : 1 ≤ Cgap := le_max_left _ _
  have hCgap : 0 < Cgap := zero_lt_one.trans_le hCgap₁
  have hC₈ : 8*Cgap ≤ C := le_max_left _ _
  have hC : 0 < C := (by positivity : 0 < 8*Cgap).trans_le hC₈
  have hCgapC : Cgap ≤ C := by linarith only [hCgap₁,hC₈]
  have hUC : U+1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hHC : H ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCinv : 1/c ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hAtrace : 0 ≤ Atrace := hWtrace.le.trans (le_max_right _ _)
  have hSlack : ShortRangeNativeOmissionReserves ω₁ ωA ωℓ ωref ξ := ⟨hTime,hHeight₁,hHeight₂⟩
  have hTforce : ω₁+ωA ≤ ωref := by linarith only [hTime,hξ]
  have hRowForce := eventually_exists_shortRange_observedSelectedForces
    (δ:=δ/4) (τ:=1/2) (κ:=r) (c:=c) (D:=H) (V:=U) (P₀:=B) (b:=3/4)
    (Cgap:=Cgap) (C:=C) (A:=Atrace) (ωW:=ωW) (tracePower:=tracePower) (q:=qmask)
    (by positivity) (by norm_num) hRef₀.le hRef hξ.le hξη hξℓ (hℓA.trans hA₁) hξ₄ hℓA.le hAW
    (by linarith only [hCore]) hTforce hℓ.le (by linarith only [hHeight₂,hξ]) hSigmaξ' hr hr₁ hc hH hU.le hB.le
    (by norm_num) hCgap₁ (le_max_right _ _) hC₈ hUC hHC hCinv (le_max_left _ _) (by norm_num [qmask])
  obtain ⟨hAlog,hBlog,hRowForce⟩ := hRowForce
  obtain ⟨omitGain,hGain,hOmit⟩ := exists_eventually_shortRange_native_exactOmission_power
    (κ:=r) (Cgap:=Cgap) (ω₁:=ω₁) (ωA:=ωA) (ωℓ:=ωℓ) (ωref:=ωref) (ξ:=ξ)
    hc hB.le (b:=3/4) (by norm_num) hC.le hAtrace
  let Blog := (B+1+7*U+5*(1:ℝ)*U)/Real.log 2
  let Alog := (4+4*(U+1))/Real.log 2+10*(U+1)+Blog
  let grid := max Cgrid 0
  obtain ⟨cRow,hcRow,hRows⟩ := exists_eventually_lsy_paddedSelected_alphaCoupling
    (ω₀:=ω₀) (ω₁:=ω₁) (D:=D+2) (qmask:=qmask) (Lgrid:=grid) (A:=A) (Csmall:=2)
    hω₀.le hω₁ hSep (by norm_num [qmask]) hCgap hCgapC hAlog hBlog (by norm_num [A]) (by norm_num) (hGain hSlack)
  have hMasks := eventually_lsy_auxiliaryGOE_anchorMask (ωℓ:=ωℓ) (ωA:=ωA) (ωW:=ωW)
    (hω₁.trans hℓ) hℓA.le hAW (q:=qmask) (by norm_num [qmask]) le_rfl
  have hWide := eventually_lsy_auxiliaryGOE_wideRankScale hδ.le hc hr hωδ
  have hSlope := eventually_lsy_auxiliaryGOE_exactSlope (β:=tracePower/2) (a:=a) (r:=r) (l:=l) (L:=L)
    (B₁:=B₁) (B₂:=B₂) (D:=H) (b:=3/4) (U:=U) (B:=B) (H:=208)
    hδ (half_pos hSigma).le (by linarith only [hSigmaξ.trans_le (min_le_right _ _)]) ha hr hr₈ hl hc
    (by norm_num) hU.le hB.le (by norm_num)
  have hCenter := eventually_measureReal_lsy_auxiliaryGOE_centerComparison (D:=D+2) (B:=B) (W:=Wtrace)
    (ω₀:=ω₀) (ω₁:=ω₁)
    he (by positivity) hSigma hSigmae hSigmaω (by linarith only [hω₁,hSep]) hB.le hWtrace.le 212
  let Cctr := 36*(2*max Wtrace 5+2*B)
  have hCctr : 0 ≤ Cctr := by unfold Cctr; positivity
  let Cfinal := max grid Cctr
  have hCfinal : 0 ≤ Cfinal := hCctr.trans (le_max_right _ _)
  have hDim : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    omega
  have hLarge := (tendsto_natCast_atTop_atTop.comp hDim).eventually_ge_atTop (16*Cgap^2+3)
  refine ⟨Cfinal,cRow,hCfinal,hcRow,?_⟩
  filter_upwards [hAnchor,hDim.eventually hRowForce,hDim.eventually hOmit,hRows,hMasks,hWide,hSlope,hCenter,
    hLarge,eventually_ge_atTop (1:ℕ)] with n hAnchor hRowForce hOmit hRows hMasks hWide hSlope hCenter hLarge hn
  intro N M κ t₀ G t₁ T S hEnd I₀ origin i₀ p ρ cutoff near Q₀ Seed Ω P outer gap
  let g := N^(δ-1)
  have hM₁ : 1 ≤ M := Nat.one_le_cast.mpr (Nat.succ_pos (2*n))
  have hM : 0 < M := zero_lt_one.trans_le hM₁
  have hM₃ : 3 ≤ M := by dsimp only [M]; exact_mod_cast (by omega : 3 ≤ 2*n+1)
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr (Nat.succ_pos n)
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  have hκ₁ : κ ≤ 1 := (dysonPaddedEnergyScale_bounds n).2
  have hp : p ∈ Ioc (0:ℝ) 1 := by dsimp [p]; split <;> norm_num
  obtain ⟨hT,k,lo₀,hi₀,f,Q,hQ,R,hMid,hG,ht₀,hTQuarter,hShort,hSourceNative,hLowNative,hSClock,hClockLow,
    hClockUp,hLo,hHi,hk,hK,hf,hNativeRank,hFL,hFR,hCut,hSmooth,hProb,il,iu,hInner,hBand,pos,mRate,
    good,hPos,hRates,hMono,hGood,hTail,hFrame⟩ := hAnchor
  have hS : S = 9*t₁ := hSClock
  change dysonPaddedLabel i₀ f (dysonPaddedRank i₀ lo₀:ℝ) ≤ -(a*(κ*G)) at hFL
  change a*(κ*G) ≤ dysonPaddedLabel i₀ f (dysonPaddedRank i₀ hi₀:ℝ) at hFR
  let _ := hQ
  let QP := P.prod Q
  let lo := dysonPaddedRank i₀ lo₀
  let hi := dysonPaddedRank i₀ hi₀
  let F := dysonPaddedLabel i₀ f
  let X₀ := DysonPaddedPairWindow.normalizedStartPair
    (center:=fun _ => i₀) (outer:=outer) (gap:=gap) (d:=dysonPaddedMatrixStarts) (fun _ => 0)
  let μ (v : Seed × I) := interpolationReferenceMeasure p lo hi F
    (affineSpectralPosition (X₀ false (v.1,0)) (X₀ true (v.1,0)-X₀ false (v.1,0)) v.2.val)
  let γ (v : Seed × I) (t : ℝ) (i : Fin (2*n+1)) :=
    let _ : IsProbabilityMeasure (μ v) := hProb v
    classicalSpectralLocation (fun x => (freeSpectralMeasureLaw (μ v) t).real (Iic x)) (((i:ℝ)+p)/M)
  let radius := r*(κ*G)
  let width := M*c*radius/8
  let Utime : ℝ≥0 := ⟨S,(mul_pos hκ hT).le⟩
  let aN := NNReal.coe_nonneg Utime
  let K := ⌊width⌋₊
  let ell := ⌊M^ωℓ⌋₊
  have hU₀ : 0 < Utime := NNReal.coe_pos.mp (mul_pos hκ hT)
  have hU₁ : (Utime:ℝ) ≤ 1 := by
    change κ*T ≤ 1
    exact (mul_le_of_le_one_left hT.le hκ₁).trans (hTQuarter.trans (by norm_num))
  have hUcap : (Utime:ℝ) ≤ DysonPaddedPairWindow.normalizedHorizon n 1 := by
    rw [DysonPaddedPairWindow.normalizedHorizon_eq,NNReal.coe_one,mul_one]
    exact mul_le_of_le_one_right hκ.le (hTQuarter.trans (by norm_num))
  have hG₁ : G ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hδ.le)
  have hκG : 0 < κ*G := mul_pos hκ hG
  have hGnorm : κ*G ≤ 1 := (mul_le_of_le_one_left hG.le hκ₁).trans hG₁
  have hRadius : 0 < radius := mul_pos hr hκG
  have hTshort : T ≤ t₀ := hShort.trans (mul_le_of_le_one_left ht₀.le
    (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr (by linarith only [hSep,hω₁]))))
  have hNormClock : (Utime:ℝ) ≤ 10*M^ω₁/M := by
    change S ≤ 10*M^ω₁/M
    rw [hS]
    change 9*M^(ω₁-1) ≤ 10*M^ω₁/M
    rw [Real.rpow_sub hM,Real.rpow_one,mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num : (9:ℝ) ≤ 10) (div_nonneg (Real.rpow_nonneg hM.le _) hM.le)
  have hWidePow : M^(ω₀/2) ≤ width := hWide
  have hWideW : M^ωW ≤ width := (Real.rpow_le_rpow_of_exponent_le hM₁ hW₀.le).trans hWidePow
  have hWidthK : width ≤ (k:ℝ) := by
    have hF₀ := (hSmooth.center (0:ℝ) ⟨le_rfl,zero_le_one⟩).1
    have hWhere : (origin:ℝ) ∈ Icc (lo:ℝ) (hi:ℝ) :=
      ⟨by exact_mod_cast hMid.1.le,by exact_mod_cast hMid.2.le⟩
    have hLoWhere : (lo:ℝ) ∈ Icc (lo:ℝ) (hi:ℝ) := ⟨le_rfl,hWhere.1.trans hWhere.2⟩
    have hLeft := (hSmooth.chart (0:ℝ) ⟨le_rfl,zero_le_one⟩).2.1
      (origin:ℝ) hWhere (lo:ℝ) hLoWhere
    change F (origin:ℝ) = 0 at hF₀
    change |F (origin:ℝ)-F (lo:ℝ)| ≤ _ at hLeft
    rw [hF₀,zero_sub,abs_neg,abs_of_nonpos (hFL.trans (neg_nonpos.mpr (mul_nonneg ha.le hκG.le))),
      abs_of_nonneg (sub_nonneg.mpr hWhere.1)] at hLeft
    rw [show (origin:ℝ)-(lo:ℝ) = (k:ℝ) by rw [hLo]; ring] at hLeft
    have hLK : a*(κ*G) ≤ (1/(1/(2*Real.pi))/M)*(k:ℝ) := by
      simpa only [neg_neg] using (neg_le_neg hFL).trans hLeft
    have hScaled : (1/(1/(2*Real.pi))/M)*width ≤ a*(κ*G) := by
      have hL : 0 < (1/(1/(2*Real.pi)):ℝ) := by positivity
      have he : (1/(1/(2*Real.pi))/M)*width = ((1/(1/(2*Real.pi)))*c)*(radius/8) := by
        dsimp [width]; field_simp
      rw [he]
      refine (mul_le_of_le_one_left (by positivity) hLc).trans ?_
      have h := mul_le_mul_of_nonneg_right hr₈ hκG.le
      dsimp [radius]
      nlinarith only [h,hRadius]
    exact le_of_mul_le_mul_left (hScaled.trans hLK) (by positivity)
  obtain ⟨k₀,lAux,rAux,hWk,hFrac,hLA,hRA,hKLo,hKHi,hBandInt,hEll,hHalo⟩ :=
    hMasks lo hi il iu k width hLo hHi hWidthK hWideW hBand
  let cut := ⌊qmask*(k₀:ℝ)⌋₊
  let left := origin.val-cut
  let right := origin.val+cut
  let J := shortRangeIndexNeighbors (n:=2*n+1) left right ell
  let ext := Finset.univ.filter (fun i : Fin (2*n+1) => ⌊M^ωA⌋₊ < Nat.dist i.val origin.val)
  have hd (b : Bool) : Measurable (dysonPaddedMatrixStarts (n:=n+1) b) := by
    cases b
    · exact (continuous_ascendingGOEEigenvalues _).measurable.comp measurable_snd
    · exact (continuous_ascendingGOEEigenvalues _).measurable.comp measurable_fst
  obtain ⟨hJsym,hJno,hJadj⟩ := shortRangeIndexNeighbors_admissible (n:=2*n) left right ell hEll
  obtain ⟨W,X,hx₀,hy₀,hNoiseM,hZ,hF,hX,hΓ,hm,hBrown,hNoise,hFresh,hAtStart,hPrefix,hFull,hActual⟩ :=
    R.exists_normalizedObservedShortenedFlow hd (fun _ => 0) hU₀ hUcap J ext hJsym hJno hJadj origin hPos hRates
  let noise (w : Ω) := restrictDysonWindowPath hUcap (R.normalizedSignal w.2)
  let Z (u : Ω × I) := restrictDysonWindowPath hUcap (R.normalizedPath 0 u.2 u.1)
  let Γ (u : Ω × I) := dysonWindowPack (2*n+1) S (pos (u.1.1,u.2))
  let rates (u : Ω × I) := mRate (u.1.1,u.2)
  let start (w : Ω) (α : I) := dysonInterpolateInitial α.val (X₀ true w) (X₀ false w)
  simp only [mul_zero,add_zero] at hZ hF hPrefix hFull hActual
  have hTrack (w : Ω) (a : I) (t : I₀) : Z (w,a) t = R.normalizedTraceTrack (fun _ => 0) w a.val t.val := by
    have ht : t.val ∈ Icc (0:ℝ) (DysonPaddedPairWindow.normalizedHorizon n 1) :=
      ⟨t.property.1,t.property.2.trans hUcap⟩
    simp only [DysonPaddedPairWindow.normalizedTraceTrack,dite_eq_left a.property,mul_zero,add_zero,
      extendDysonWindowPath_of_mem _ _ ht]
    rfl
  have hOriginBand : origin ∈ Icc il iu := (hBand origin).2 (by rw [sub_self,abs_zero]; positivity)
  have hProject : (projIcc il iu hInner origin).val = origin :=
    congrArg Subtype.val (projIcc_of_mem hInner hOriginBand)
  have hBounds (w : Ω) (hw : w ∈ good) (b : Bool) : ∀ i, |X₀ b w i| ≤ M^(208:ℝ) := by
    intro i
    refine ((hFrame w hw).1 b).2.2 i |>.trans ?_
    have hm : (4:ℝ) ≤ M^(3:ℝ) := by
      change (4:ℝ) ≤ M^((3:ℕ):ℝ)
      rw [Real.rpow_natCast]
      exact (by norm_num : (4:ℝ) ≤ 3^3).trans (pow_le_pow_left₀ (by norm_num) hM₃ 3)
    exact (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hM.le _)).trans_eq (by
      rw [← Real.rpow_add hM]; norm_num)
  have hStartEnd (w : Ω) (b : Bool) :
      affineSpectralPosition (X₀ false (w.1,0)) (X₀ true (w.1,0)-X₀ false (w.1,0))
        (dysonPaddedEndpointLabel b).val = X₀ b w := by
    have hEq (b : Bool) : X₀ b (w.1,0) = X₀ b w := rfl
    funext j
    cases b
    · change X₀ false (w.1,0) j+0*(X₀ true (w.1,0) j-X₀ false (w.1,0) j) = X₀ false w j
      rw [zero_mul,add_zero,hEq false]
    · change X₀ false (w.1,0) j+1*(X₀ true (w.1,0) j-X₀ false (w.1,0) j) = X₀ true w j
      rw [hEq false,hEq true]
      ring
  have hPure (w : Ω) (hw : w ∈ good) (b : Bool) :
      Monotone (X₀ b w) ∧ ∀ j ∈ Icc lo hi, |X₀ b w j-F j| ≤ M^(tracePower/2-1) := by
    obtain ⟨_,_,hOrder,hMatch,_⟩ := (hFrame w hw).2 (dysonPaddedEndpointLabel b)
    change Monotone (affineSpectralPosition (X₀ false (w.1,0))
      (X₀ true (w.1,0)-X₀ false (w.1,0)) (dysonPaddedEndpointLabel b).val) at hOrder
    change (∀ j ∈ Icc lo hi, |affineSpectralPosition (X₀ false (w.1,0))
      (X₀ true (w.1,0)-X₀ false (w.1,0)) (dysonPaddedEndpointLabel b).val j-F j| ≤ M^(tracePower/2-1)) at hMatch
    rw [hStartEnd w b] at hOrder hMatch
    exact ⟨hOrder,hMatch⟩
  have hFcont : Continuous F := hSmooth.jointContinuous.comp
    ((continuous_const : Continuous (fun _ : ℝ => (0:ℝ))).prodMk continuous_id)
  have hLabelBound : ∀ u ∈ Icc (lo:ℝ) (hi:ℝ), |F u| ≤ κ*G/16 := by
    rw [show κ*G/16 = κ*(G/16) by ring]
    exact abs_dysonPaddedLabel_le_of_native i₀ lo₀ hi₀ (fun j hj => (hNativeRank j hj).1)
  let LabelData (w : Ω) (d : I → ℝ → ℝ) : Prop :=
    (∀ a : I, ∀ t : I₀, 0 < t.val →
      HasDerivWithinAt (fun b : ℝ => rates (w,projIcc 0 1 zero_le_one b) origin t)
        (d a t.val) (Icc 0 1) a.val) ∧
    (∀ a : I, ContinuousOn (d a) (Ioc 0 S)) ∧
    ∀ a : I, ∀ t ∈ Ioc 0 S, |d a t| ≤ M^(210:ℝ)
  have hSlopes : ∀ᵐ w ∂(QP.restrict good), ∃ d, LabelData w d := by
    filter_upwards [ae_restrict_mem hGood] with w hw
    obtain ⟨d,hJoint,hDer,hBound⟩ := hSlope G g t₀ T hG hG₁ le_rfl hLowNative hSourceNative hT hTshort
      hp.1.le hp.2 (i₀:=origin) hCut hFcont (X₀ true w) (X₀ false w) (semicircleDensity 0)
      (fun α => isProbabilityMeasure_interpolationReferenceMeasure hp.1.le hp.2 hCut hFcont.measurable _)
      hSmooth hFL hFR hLabelBound (by
        intro α hα
        let a : I := ⟨α,hα⟩
        obtain ⟨hBulk,_,hOrder,hMatch,_,hMass,_,_⟩ := (hFrame w hw).2 a
        exact ⟨hOrder,hMatch,hBulk,hMass⟩) (hBounds w hw true) (hBounds w hw false)
      (fun a => rates (w,a) origin) (by
        intro a t ht
        obtain ⟨_,_,_,_,_,_,_,_,_,hPaths⟩ := (hFrame w hw).2 a
        obtain ⟨hh,hRate,_⟩ := (hPaths t).1 origin
        rw [hProject] at hh
        exact (hRate ht).trans (congrArg (fun E : ℝ =>
          (freeSpectralMeasureStieltjes (μ (w.1,a)) t.val (E:ℂ)).re) hh))
    refine ⟨d,hDer,fun a => continuousOn_iff_continuous_domRestrict.mpr
      (hJoint.comp (continuous_const.prodMk continuous_id)),?_⟩
    intro a t ht
    have h := hBound a t ht
    change |d a t| ≤ M^((208:ℝ)+2) at h
    simpa only [show (208:ℝ)+2=210 by norm_num] using h
  classical
  let selected (w : Ω) : I → ℝ → ℝ := if hw : ∃ d, LabelData w d then Classical.choose hw else 0
  have hSelected : ∀ᵐ w ∂(QP.restrict good), LabelData w (selected w) := by
    filter_upwards [hSlopes] with w hw
    unfold selected
    rw [dite_eq_left hw]
    exact Classical.choose_spec hw
  let q' := (q+1)/2
  let traceL (_ : I) := q'*F (lo:ℝ)
  let traceR (_ : I) := q'*F (hi:ℝ)
  have hRegion (a₀ : I) : traceL a₀ ≤ -(2*radius) ∧ 2*radius ≤ traceR a₀ := by
    have hqq' : q ≤ q' := by norm_num [q,q']
    have hBound : 4*r ≤ q*a := hr₄
    have hD := mul_le_mul_of_nonneg_right (hBound.trans (mul_le_mul_of_nonneg_right hqq' ha.le)) hκG.le
    have h2 : 2*radius ≤ q'*(a*(κ*G)) := by change 2*(r*(κ*G)) ≤ _; nlinarith only [hD,show 0 ≤ r*(κ*G) from hRadius.le]
    have h₀ : F lo ≤ -(a*(κ*G)) := hFL
    have h₁ : a*(κ*G) ≤ F hi := hFR
    have hLo := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ q' by norm_num [q,q'])
    have hHi := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ q' by norm_num [q,q'])
    exact ⟨hLo.trans (by rw [mul_neg]; exact neg_le_neg h2),h2.trans hHi⟩
  obtain ⟨omission,hOmission,hBudget,hExact,hMin,hkFloor,hGap,hEst⟩ := hRowForce QP (κ*G) (κ*t₀)
    Utime hU₀ k₀ lAux rAux origin il iu hInner hκG hGnorm p (semicircleDensity 0) (M^(212:ℕ))
    hClockLow hClockUp hNormClock hWideW hWk hFrac hLA hRA hBand
    start noise Z X (fun u => pos (u.1.1,u.2)) rates (fun u => μ (u.1.1,u.2))
    (fun u => hProb (u.1.1,u.2)) (fun _ i => F i) traceL traceR
    good hGood (hFull.mono fun _ hw => hw.2) hActual (one_le_pow₀ hM₁) hRegion (by
      intro w hw a
      obtain ⟨hBulk,hAnchors,_,_,_,_,hZero,_,_,hPaths⟩ := (hFrame w hw).2 a
      refine ⟨hBulk,fun i hi => (hAnchors i hi).2,hZero,fun t => hMono (w.1,a) t,?_,?_,?_⟩
      · intro t i hi
        change |Z (w,a) t i-pos (w.1,a) i t| ≤ M^ξ/M
        rw [hTrack w a t]
        exact ((hPaths t).2.1 i hi).trans_eq (by rw [Real.rpow_sub hM,Real.rpow_one])
      · intro t E hE y hy
        let z := (E:ℂ)+(y:ℂ)*Complex.I
        change ‖stieltjesVector (Z (w,a) t) z-freeSpectralMeasureStieltjes (μ (w.1,a)) t.val z‖ ≤ Atrace*M^ξ/(M*y)
        rw [hTrack w a t]
        have hy₀ : M^(tracePower-1) ≤ y := by rw [Real.rpow_sub hM,Real.rpow_one]; exact hy.1
        have hTrace := (hPaths t).2.2.1 E hE y ⟨hy₀,hy.2⟩
        have hDen : 0 ≤ M*y := mul_nonneg hM.le ((Real.rpow_nonneg hM.le _).trans hy₀)
        exact hTrace.trans (div_le_div_of_nonneg_right
          (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le hM₁ hSigmaξ')
            (Real.rpow_nonneg hM.le _) hAtrace) hDen)
      · intro t
        obtain ⟨hP,_,_,_,hRelative⟩ := hPaths t
        exact ⟨hP,fun i j => ⟨(hRelative i j).1,(hRelative i j).2.2⟩⟩)
  have hSharp := hOmit (κ*G) (κ*t₀) Utime omission aN hNormClock hExact hSlack
  have hΓeq (w : Ω) (hw : w ∈ good) (a : I) (t : I₀) (i : Fin (2*n+1)) (hi : i ∈ Icc il iu) :
      pos (w.1,a) i t = γ (w.1,a) t.val i := by
    have hP := congrArg Subtype.val (projIcc_of_mem hInner hi)
    obtain ⟨_,_,_,_,_,_,_,_,_,hPaths⟩ := (hFrame w hw).2 a
    have hQ := (hPaths t).1 i
    rw [hP] at hQ
    exact hQ.1
  have hCenterData (w : Ω) (hw : w ∈ good) (a : I) :
      LSYPaddedObservedCenter (μ (w.1,a)) aN (((origin:ℝ)+p)/M) (pos (w.1,a) origin) (rates (w,a) origin) := by
    obtain ⟨_,_,_,_,_,_,hZero,_,_,hPaths⟩ := (hFrame w hw).2 a
    refine ⟨hProb (w.1,a),fun t => hΓeq w hw a t origin hOriginBand,?_,fun t => ((hPaths t).1 origin).2.2⟩
    exact (hΓeq w hw a ⟨0,le_rfl,aN⟩ origin hOriginBand).trans hZero
  have hCenterEq (w : Ω) (hw : w ∈ good) (a : I) (t : I₀) (i : Fin (2*n+1)) :
      dysonWindowCenteredByRate aN (Z (w,a)) (rates (w,a) origin) t i =
        R.normalizedTraceTrack (fun _ => 0) w a.val t.val i-pos (w.1,a) origin t := by
    calc
      _ = Z (w,a) t i-pos (w.1,a) origin t := (hCenterData w hw a).centeredByRate_apply (Z (w,a)) t i
      _ = _ := congrArg (fun z : Fin (2*n+1) → ℝ => z i-pos (w.1,a) origin t) (hTrack w a t)
  have hCenterTail : QP.real {w | w ∈ good ∧ ∃ b : Bool, ∃ t : I₀,
      Cfinal*M^(e+ω₁-1-ω₀/2) < |pos (w.1,dysonPaddedEndpointLabel b) origin t|} ≤ M^(-(D+2)) := by
    have hScaleTop : κ*t₀ ≤ 1 := hClockUp.trans (mul_le_one₀
      (Real.rpow_le_one_of_one_le_of_nonpos hM₁ (by linarith only [hδ]))
      (sq_nonneg (κ*G)) ((sq_le_one_iff_abs_le_one _).mpr (by rw [abs_of_pos hκG]; exact hGnorm)))
    have hCompare := hCenter R hT.le (hTQuarter.trans (by norm_num)) hClockLow hScaleTop hSClock.le hRadius hc good
      (fun w b => μ (w.1,dysonPaddedEndpointLabel b)) (fun w b s => γ (w.1,dysonPaddedEndpointLabel b) s origin)
      (by
        intro w hw b
        let a := dysonPaddedEndpointLabel b
        have hP : IsProbabilityMeasure (μ (w.1,a)) := hProb (w.1,a)
        let _ := hP
        obtain ⟨hBulk,hAnchors,_,_,_,hMass,hZero,_,_,hPaths⟩ := (hFrame w hw).2 a
        have hZeroF : F (origin:ℝ) = 0 := (hSmooth.center a.val a.property).1
        have hAnchor := (hAnchors origin hOriginBand).2
        change CanonicalMixedInnerAnchorData (μ (w.1,a)) 0 radius S (((origin:ℝ)+p)/M) (F origin) at hAnchor
        rw [hZeroF] at hAnchor
        obtain ⟨hCont,_,hLoc,hDer⟩ := canonicalMixedBulkWindow_centerTrajectory hBulk hAnchor hMass
        refine ⟨hP,hBulk,hCont,hZero,hLoc,hDer,?_⟩
        intro s hs v hv
        have hR₀ : 0 ≤ 2*radius := by positivity
        have hE : (0:ℝ) ∈ Icc (traceL a) (traceR a) :=
          ⟨(hRegion a).1.trans (neg_nonpos.mpr hR₀),hR₀.trans (hRegion a).2⟩
        have hZ : (0:ℂ)+(v:ℂ)*Complex.I = ⟨0,v⟩ := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
        simpa only [hZ,Complex.ofReal_zero] using (hPaths ⟨s,hs⟩).2.2.1 0 hE v hv)
    refine (measureReal_mono ?_).trans hCompare
    rintro w ⟨hw,b,t,ht⟩
    rw [hΓeq w hw (dysonPaddedEndpointLabel b) t origin hOriginBand] at ht
    exact ⟨hw,b,t.val,t.property,lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hM.le _)) ht⟩
  let Qgood := QP.restrict good
  let d (u : Ω × I) := selected u.1 u.2
  let m (u : Ω × I) := rates u origin
  let minGap := (1/(M*Cgap))*(ell:ℝ)/2
  have hRestrict : Qgood ≤ QP := Measure.restrict_le_self
  have hRough (w : Ω) (hw : w ∈ good) : ‖X₀ true w-X₀ false w‖ ≤ 2*M^(208:ℝ) := by
    have h (b : Bool) : ‖X₀ b w‖ ≤ M^(208:ℝ) :=
      (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hM.le _)).2 (fun i => by
        simpa only [Real.norm_eq_abs] using hBounds w hw b i)
    exact ((norm_sub_le _ _).trans (add_le_add (h true) (h false))).trans_eq (by ring)
  have hVarInput : ∀ᵐ w ∂Qgood,
      ‖X₀ true w-X₀ false w‖ ≤ 2*M^(208:ℝ) ∧
      Continuous (fun a : I => Z (w,a)) ∧
      (∀ a : I, ((start w a,noise w),Z (w,a)) ∈ dysonWindowSolutionGraph (2*n+1) aN) ∧
      LabelData w (selected w) ∧
      ∀ (a : I) t i, i ∈ ext → ∀ j ∈ Finset.univ \ J i, j ≠ i →
        minGap ≤ |Z (w,a) t i-Z (w,a) t j| := by
    filter_upwards [ae_mono hRestrict hFull,hSelected,hGap,ae_restrict_mem hGood] with w hZ hDer hSeparation hw
    exact ⟨hRough w hw,hZ.1,hZ.2,hDer,fun a t i _ j hj hne => hSeparation a t i j hj hne.symm⟩
  have hClose (a : I) : ∀ᵐ w ∂Qgood,
      ‖X (w,a)-dysonWindowCenteredByRate aN (Z (w,a)) (m (w,a))‖ ≤ (Utime:ℝ)*omission := by
    filter_upwards [ae_mono hRestrict (hEst a).1,ae_restrict_mem hGood] with w hw hwg
    exact hw hwg
  have hVariation := shortRangeObservedLabelVariation_of_actual_paths Qgood
    (NNReal.coe_pos.mpr hU₀) hU₁ J hJsym ext hCgap hEll hLarge 208 hx₀ hy₀
    hNoiseM hZ ((measurable_pi_apply origin).comp hm) (d:=d)
    (hVarInput.mono fun w hw => ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1.1,hw.2.2.2.1.2.1,
      (fun a t ht => by
        have h := hw.2.2.2.1.2.2 a t ht
        change |d (w,a) t| ≤ M^((208:ℝ)+2)
        simpa only [show (208:ℝ)+2=210 by norm_num] using h),hw.2.2.2.2⟩)
    (fun a => ae_mono hRestrict (hActual a)) hClose
  have hGoodTail : QP.real goodᶜ ≤ M^(-(D+228)) := by
    have hE : M^(-Dframe) = M^(-(D+228))/M^2 := by
      rw [show -Dframe = -(D+228)-2 by dsimp [Dframe]; ring,Real.rpow_sub hM,Real.rpow_two]
    have hF := Real.rpow_le_rpow_of_exponent_le hM₁ (show -(Dframe+2) ≤ -Dframe by linarith)
    refine hTail.trans ((add_le_add (add_le_add hF hF) le_rfl).trans ?_)
    rw [hE,← add_div,← add_div,div_le_iff₀ (sq_pos_of_pos hM)]
    have h3 : (3:ℝ) ≤ M^2 := (by norm_num : (3:ℝ) ≤ 3^2).trans (pow_le_pow_left₀ (by norm_num) hM₃ 2)
    calc
      _ = 3*M^(-(D+228)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hM.le _)).trans_eq (mul_comm _ _)
  have hTailSmall : QP.real goodᶜ ≤ M^(-(D+2)) := hGoodTail.trans
    (Real.rpow_le_rpow_of_exponent_le hM₁ (by linarith))
  have hAbsNat (j : Fin (2*n+1)) : |(j:ℝ)-(origin:ℝ)| = (Nat.dist j.val origin.val:ℝ) := by
    by_cases hj : j.val ≤ origin.val
    · have hx : (j:ℝ) ≤ (origin:ℝ) := by exact_mod_cast hj
      rw [abs_of_nonpos (sub_nonpos.mpr hx),neg_sub,Nat.dist_eq_sub_of_le hj,Nat.cast_sub hj]
    · have hj' : origin.val ≤ j.val := le_of_not_ge hj
      have hx : (origin:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj'
      rw [abs_of_nonneg (sub_nonneg.mpr hx),Nat.dist_eq_sub_of_le_right hj',Nat.cast_sub hj']
  let core := shortRangeIndexBlock origin ⌊M^ωA⌋₊
  let d₀ (w : Ω) := X₀ true w-X₀ false w
  have hDisp : ∀ᵐ w ∂Qgood,
      (∀ j ∈ core, |d₀ w j| ≤ 2*M^ξ/M) ∧ ∀ j, |d₀ w j| ≤ 2*M^A := by
    filter_upwards [ae_restrict_mem hGood] with w hw
    refine ⟨?_,?_⟩
    · intro j hj
      have hdj : Nat.dist origin.val j.val ≤ ⌊M^ωA⌋₊ := (Finset.mem_filter.1 hj).2
      rw [Nat.dist_comm] at hdj
      have hCentral : |(j:ℝ)-(origin:ℝ)| ≤ M^ωA := by
        rw [hAbsNat]
        exact (show (Nat.dist j.val origin.val:ℝ) ≤ (⌊M^ωA⌋₊:ℝ) by exact_mod_cast hdj).trans
          (Nat.floor_le (Real.rpow_nonneg hM.le _))
      have hB := (hBand j).2 (hCentral.trans ((Real.rpow_le_rpow_of_exponent_le hM₁ hAW.le).trans hWideW))
      have hChart := (((hFrame w hw).2 (0:I)).2.1 j hB).1
      have hJ : j ∈ Icc lo hi := ⟨by exact_mod_cast hChart.1.le,by exact_mod_cast hChart.2.le⟩
      have hx := (hPure w hw true).2 j hJ
      have hy := (hPure w hw false).2 j hJ
      change |X₀ true w j-X₀ false w j| ≤ _
      have hy' : |F j-X₀ false w j| ≤ M^(tracePower/2-1) := by rw [abs_sub_comm]; exact hy
      have h := (abs_sub_le (X₀ true w j) (F j) (X₀ false w j)).trans (add_le_add hx hy')
      refine h.trans ?_
      have he : M^(ξ-1) = M^ξ/M := by rw [Real.rpow_sub hM,Real.rpow_one]
      rw [mul_div_assoc,← he]
      have hep : tracePower/2-1 ≤ ξ-1 := by linarith only [hSigmaξ',hSigma]
      linarith only [Real.rpow_le_rpow_of_exponent_le hM₁ hep]
    · intro j
      calc
        |d₀ w j| = ‖d₀ w j‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖d₀ w‖ := norm_le_pi_norm (d₀ w) j
        _ ≤ 2*M^(208:ℝ) := hRough w hw
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM₁ (by norm_num [A])) (by norm_num)
  have hGridData (w : Ω) (hw : w ∈ good) (a : I) (t : I₀) (i : Fin (2*n+1))
      (hI : |(i:ℝ)-(origin:ℝ)| ≤ M^(ω₀/2)) :
      |pos (w.1,a) i t-pos (w.1,a) origin t-(((i:ℝ)-(origin:ℝ))/M)/semicircleDensity 0| ≤ grid/M := by
    have hi := (hBand i).2 (hI.trans hWidePow)
    obtain ⟨_,_,_,_,_,_,_,_,hGrid,_⟩ := (hFrame w hw).2 a
    rw [hΓeq w hw a t i hi,hΓeq w hw a t origin hOriginBand]
    exact (hGrid t i hI).trans (div_le_div_of_nonneg_right (le_max_left _ _) hM.le)
  let raw (s : ℝ≥0) := MeasurableSpace.comap (dysonBrownianProductPast (Ω:=Seed) (fun i t ω => W i ω t) s) inferInstance
  let rank (i : Fin (2*n+1)) (u : ℝ≥0) (w : Ω) := W i w.2 u
  have hRaw : Monotone raw := monotone_dysonBrownianProductPast_comap (fun i t ω => W i ω t)
  let slope : ℝ≥0 := ⟨M^(A+1),Real.rpow_nonneg hM.le _⟩
  let cap : ℝ≥0 := ⟨M^(212:ℝ),Real.rpow_nonneg hM.le _⟩
  have hVariation' : ShortRangeObservedLabelVariation Qgood aN J ext (X₀ true) (X₀ false)
      noise Z X m minGap slope cap (2*((Utime:ℝ)*omission)) := by
    change ShortRangeObservedLabelVariation Qgood aN J ext (X₀ true) (X₀ false)
      noise Z X m minGap ⟨M^((208:ℝ)+2),Real.rpow_nonneg hM.le _⟩
      ⟨M^((208:ℝ)+4),Real.rpow_nonneg hM.le _⟩ (2*((Utime:ℝ)*omission)) at hVariation
    exact (by
      simpa only [slope,cap,show A+1=(208:ℝ)+2 by norm_num [A],show (208:ℝ)+4=212 by norm_num] using hVariation)
  have hUTwo : 2*t₁ ≤ (Utime:ℝ) := by
    change 2*t₁ ≤ S
    rw [hS]
    linarith only [show 0 ≤ t₁ by positivity]
  have hRowsResult := hRows QP raw hRaw il iu Utime k₀ K hU₁ hUTwo hNormClock hEll (hWideW.trans hWk)
    hKLo hKHi hHalo (fun i => (hBandInt i).symm) (fun i hi => (hBand i).2 (hi.trans hWidePow))
    good (X₀ true) (X₀ false) noise Z X Γ rates rank hGood
    (hGoodTail.trans (Real.rpow_le_rpow_of_exponent_le hM₁ (by norm_num [A]; linarith))) hX
    (hx₀.sub hy₀).aemeasurable (fun i => (hBrown i).2) hFresh (.of_forall fun w i => (W i w.2).continuous)
    hNoise hPrefix hAtStart hActual (by
      intro a
      filter_upwards [(hEst a).2] with w hw hwg t
      obtain ⟨hMono,hGlobal,hLocal,hSpace,hDiff⟩ := hw hwg t
      have hB (i : Fin (2*n+1)) (hi : i ∈ Icc il iu) :
          i ∈ Finset.univ.filter (fun i : Fin (2*n+1) => i ∈ Icc il iu) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
      exact ⟨hMono,hGlobal,fun i hi => hLocal i (hB i hi),
        fun i hi j hj => hSpace i (hB i hi) j (hB j hj),hGridData w hwg a t,hDiff⟩)
    hDisp omission (2*((Utime:ℝ)*omission)) cap hOmission hSharp hClose hVariation'
  have hNearExp : ω₁+εcut < ω₀/2 := by
    have hεB : 0 < εa/2 := by positivity
    linarith only [hNearA,hεB,hAW,hW₀]
  have hNearSize : M^(ω₁+εcut) < M^(ω₀/2) := Real.rpow_lt_rpow_of_exponent_lt
    ((by norm_num : (1:ℝ)<3).trans_le hM₃) hNearExp
  have hNearFloor : ⌊M^(ω₁+εcut)⌋₊ ≤ K := Nat.floor_mono (hNearSize.le.trans hWidePow)
  have hNearChart (j : Fin (2*n+1)) (hj : j ∈ near) : (j:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ) := by
    have hj' : Nat.dist j.val origin.val ≤ ⌊M^(ω₁+εcut)⌋₊ := by
      rw [Nat.dist_comm]
      exact (Finset.mem_filter.1 hj).2
    have hD : |(j:ℝ)-(origin:ℝ)| ≤ M^(ω₁+εcut) := by
      rw [hAbsNat]
      exact (show (Nat.dist j.val origin.val:ℝ) ≤ (⌊M^(ω₁+εcut)⌋₊:ℝ) by exact_mod_cast hj').trans
        (Nat.floor_le (Real.rpow_nonneg hM.le _))
    have hRoom := abs_lt.mp (hD.trans_lt (hNearSize.trans_le (hWidePow.trans hWidthK)))
    rw [hLo,hHi]
    exact ⟨by linarith only [hRoom.1],by linarith only [hRoom.2]⟩
  refine ⟨Q,hQ,R,lo₀,hi₀,f,good,pos,hMid.1,hMid.2,hf,hPos,hGood,hClockLow,hTQuarter,hFL,hFR,hSmooth,
    hNearFloor.trans hKLo,(add_le_add_right hNearFloor origin.val).trans_lt hKHi,hNearChart,
    hTailSmall,hNativeRank,?_,hCenterTail,?_⟩
  · intro w hw b
    obtain ⟨hStrict,hCap,_⟩ := (hFrame w hw).1 b
    obtain ⟨hOrder,hMatch⟩ := hPure w hw b
    refine ⟨hStrict,hCap,hOrder,hMatch,?_⟩
    intro t i hi
    obtain ⟨_,_,_,_,_,_,_,_,_,hPaths⟩ := (hFrame w hw).2 (dysonPaddedEndpointLabel b)
    exact ⟨(hPaths t).2.1 i ((hBand i).2 (hi.trans hWidePow)),
      (hGridData w hw (dysonPaddedEndpointLabel b) t i hi).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) hM.le)⟩
  · refine (measureReal_mono ?_).trans hRowsResult
    rintro w ⟨hw,i,hi,hBad⟩
    let t : I₀ := ⟨t₁,hEnd⟩
    have hClock : t.val ∈ Icc (t₁-M^(-(4*εa))*t₁) (t₁+M^(-(4*εa))*t₁) := by
      have hN : 0 ≤ M^(-(4*εa))*t₁ := by positivity
      change t₁ ∈ Icc _ _
      exact ⟨by linarith only [hN],by linarith only [hN]⟩
    refine ⟨t,hClock,i,hi,?_⟩
    rw [hCenterEq w hw 1 t i,hCenterEq w hw 0 t i]
    exact hBad

end LevyProbe
