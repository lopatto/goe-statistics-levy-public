module

public import Gaussian.LSYPaddedOriginalCenteredGapPhysical
public import Gaussian.LSYPaddedSelectedNativeRawShift
public import Gaussian.LSYPaddedSelectedNativeRawShiftMargins
public import Gaussian.LSYSelectedShiftPowers
public import Gaussian.LSYNativeFactorialObservedExpectation
public import Gaussian.LSYNativeObservedRankEvent
public import Gaussian.LSYPaddedNativeEndpointErrorPowers
public import Gaussian.LSYNativeEndpointCenterMargin
public import Gaussian.FactorialCouplingPower
public import Gaussian.CommonRestrictedGoodEvent

/-! Actual original Gaussian-flow comparison with the translated native GOE band. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology BigOperators unitInterval

namespace LevyProbe

/-- The comparison retains the actual original deformed endpoint and the
corresponding additive GOE endpoint on the one padded Brownian carrier.
The two scalar phases are full native starting statistics, centered by
their respective true classical spectra, and have the selected label
cutoff. The observed tuples have exact native rank offsets. -/
def LSYPaddedOriginalObservedFactorial {k : ℕ} (δ A τ D ω₀ ω₁ _S B : ℝ)
    (L : ℝ≥0) (F : (Fin k → ℝ) → ℝ) : Prop :=
  let εa := min (ω₁/120) ((ω₀/2-ω₁)/64)
  let ωℓ := ω₁+3*εa
  ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∀ q : ℝ, 0 < q → q ≤ min δ (ω₁/2) →
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g : ℝ) (s : ℝ≥0),
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let ρ := (semicircleDensity 0).toNNReal
      let Cghost := max (A+3) 5
      0 < G → G ≤ N^(-δ) → N^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      N^δ*g ≤ (s:ℝ) → (s:ℝ) ≤ N^(-δ)*G^2 → N^(ω₀-1) ≤ (s:ℝ) →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ ix : Fin (n+1), freeClassicalLocation u (s:ℝ) ix = 0 →
      freeDensity u s 0 = semicircleDensity 0 →
      let iy : Fin (n+1) := ⟨n/2,by omega⟩
      let center (b : Bool) := if b then ix else iy
      let P := (gaussianFrom u (s:ℝ)).prod (goe (n+1))
      let t₁ := M^(ω₁-1)
      let time := (t₁/κ).toNNReal
      let cutoff := ((M^ωℓ*(M*(ρ:ℝ))⁻¹)/κ).toNNReal
      let f := goeShiftRawHeatProfileTest time ρ cutoff (t₁*M^(εa/4)/κ)
      let ζx (w : UpperEntries (n+1)) := ∑ i : Fin (n+1),
        (f (ascendingGOEEigenvalue w i)-f (freeClassicalLocation u (s:ℝ) i))
      let ζy (w : UpperEntries (n+1)) := ∑ i : Fin (n+1),
        (f (ascendingGOEEigenvalue w i)-f (lsyGOEClassicalLocation i))
      ∀ {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q],
      ∀ R : DysonPaddedPairWindow P Q 1 center (2*N^(Cghost+200)) (N^5) dysonPaddedMatrixStarts,
      ∀ t : Icc (0:ℝ) ((1:ℝ≥0):ℝ), κ*t.val = t₁ →
        9*t.val ≤ N^(-τ)*(s:ℝ) → (s:ℝ)+t.val ≤ N^(-δ)*G^2 →
        let E := freeClassicalLocation u ((s:ℝ)+t.val) ix
        let m := ⌊N^q⌋₊
        ∃ lo hi : Fin (n+1), (lo:ℝ) = (iy:ℝ)-(m:ℝ) ∧ (hi:ℝ) = (iy:ℝ)+(m:ℝ) ∧
          ‖factorialTest (gaussianFrom u ((s:ℝ)+t.val)) E (ρ:ℝ) F-
            (∫ w, ∑ j ∈ orderedFactorialBand k (Finset.Icc lo hi),
              F (fun i => N*(ρ:ℝ)*R.nativePath false w t (j i)+ζx w.1.1-ζy w.1.2)
                ∂(P.prod Q))‖ ≤
            3^k*(L:ℝ)*C*N^(q*(k:ℝ)-θ)+16*B*N^((k:ℝ)-D)

set_option maxHeartbeats 2200000 in
/-- Exact same-carrier version of the first comparison in LSY (7.16).
The restriction to the true native GOE rank band and all exceptional
event losses are explicit. -/
theorem exists_eventually_lsy_padded_originalObservedFactorial
    {δ A τ D ω₀ ω₁ S B : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hτ : 0 < τ)
    (hD : 0 ≤ D) (hω₀ : ω₀ ≤ min 1 (2*δ)) (hω₁ : 0 < ω₁) (hSep : ω₁ < ω₀/3)
    {k : ℕ} {L : ℝ≥0} {F : (Fin k → ℝ) → ℝ}
    (hLip : LipschitzWith L F) (hB : ∀ v, ‖F v‖ ≤ B)
    (hSupport : ∀ v i, S < |v i| → F v = 0) :
    LSYPaddedOriginalObservedFactorial δ A τ D ω₀ ω₁ S B L F := by
  unfold LSYPaddedOriginalObservedFactorial
  intro εa ωℓ
  let ωA := (ωℓ+ω₀/2)/2
  let η := min εa (ωA-ωℓ)/256
  let ξ := η/2
  let sigma := ξ/8
  let εcut := εa/2
  let ε := εa/4
  let εobs := ω₁/2
  let ρ := (semicircleDensity 0).toNNReal
  have hρ' : (ρ:ℝ) = semicircleDensity 0 := Real.coe_toNNReal _ (semicircleDensity_nonneg_native 0)
  have hρ : 0 < ρ := by
    change 0 < (ρ:ℝ)
    rw [hρ',semicircleDensity_zero]
    positivity
  have hρ₀ : 0 < (ρ:ℝ) := hρ
  have hω₀₁ := hω₀.trans (min_le_left _ _)
  have hGap : ω₁ < ω₀/2 := by linarith only [hSep,hω₁]
  obtain ⟨hεa,_,hℓ,hℓA,_,_,hA₁,_,hξ,_⟩ := lsy_native_strict_endpoint_powers hω₀₁ hω₁ hGap
  change 0 < εa at hεa
  change ω₁ < ωℓ at hℓ
  change ωℓ < ωA at hℓA
  change ωA < 1 at hA₁
  change 0 < ξ at hξ
  have hCutℓ : ω₁+εcut < ωℓ := by dsimp only [εcut,ωℓ]; linarith only [hεa]
  obtain ⟨hε,hCut,hξ₀,hξTail,_,hObs,hQuad,hRefs,hWindow⟩ :=
    lsy_native_strict_selected_shift_powers hω₀₁ hω₁ hGap
  change 0 < εa/2/2 at hε
  change εa/2/2 < εcut at hCut
  change 0 ≤ ξ at hξ₀
  change ξ < εa/2/2 at hξTail
  change (∀ v ≤ ω₁/2, ξ+v < ω₁) at hObs
  change εa/2/2+2*ξ < ω₁ at hQuad
  change εa/2/2 < ω₀-2*(ω₁+εa/2/2) at hRefs
  have hεEq : εa/2/2 = ε := by unfold ε; ring
  rw [hεEq] at hε hCut hξTail hQuad hRefs
  change 2*(ω₁+εcut) ≤ ω₀ at hWindow
  have hCutWidth : ω₁+ε < ω₀/2 := by linarith only [hCut,hWindow]
  have hβWidth : sigma/2 ≤ ω₀/2 := by dsimp only [sigma]; linarith only [hε,hξTail,hCutWidth,hω₁]
  have hMatchExp : sigma/2 ≤ ξ := by dsimp only [sigma]; linarith only [hξ]
  have hFrame := exists_eventually_lsy_padded_originalCenteredGap_and_physicalCenters
    hδ hA hτ (η₀:=1) zero_lt_one hD hω₀₁ hω₁ hGap
  unfold LSYPaddedOriginalCenteredGapAndPhysicalCenters at hFrame
  obtain ⟨c,cNative,margin,Csmall,r,Bpole,Btrace,hc,hcNative,hMargin,hCsmall,hr,hBpole,hBtrace,hFrame⟩ := hFrame
  obtain ⟨Cshift,d,hCshift,hd,hRaw⟩ := exists_eventually_lsy_padded_selected_native_rawShift hρ
    (B₁:=Csmall) (τ:=1/2) (Cmatch:=1) hCsmall.le (by norm_num) zero_le_one
    hω₁ hℓ hε hCut hξ₀ hξTail (hObs εobs le_rfl) hQuad hRefs hWindow
  have hMargins := eventually_lsy_padded_selected_native_shift_margins hρ₀ hMargin hCutWidth.le hβWidth
    ((hCutℓ.trans hℓA).trans hA₁)
  have hCenterMargin := eventually_lsy_native_endpoint_center_margin (Q:=0) hδ
  let θ := min 99 (min c (min d cNative))
  have hθ : 0 < θ := lt_min (by norm_num) (lt_min hc (lt_min hd hcNative))
  let Ccenter := (2:ℝ)^(1+cNative)
  let C := (ρ:ℝ)+Cshift+2*(ρ:ℝ)+2*(ρ:ℝ)*Ccenter
  have hC : 0 < C := by unfold C Ccenter; positivity
  refine ⟨θ,C,hθ,hC,?_⟩
  intro q hq hqUp
  let β := q/2
  have hβ : 0 < β := half_pos hq
  have hβq : β < q := half_lt_self hq
  have hqδ := hqUp.trans (min_le_left _ _)
  have hqObs : q ≤ εobs := hqUp.trans (min_le_right _ _)
  have hq₀ : q ≤ ω₀/2 := hqObs.trans (by unfold εobs; linarith only [hGap,hω₁])
  have hAmplitude := eventually_lsy_padded_native_rawHeat_shift_bounds
    hδ hA hβ hω₀ hω₁ hε.le hℓ hCutWidth hD
  have hBracket := eventually_lsy_native_observed_rank_event
    (S:=S) hδ hA hβ hβq hβq hqδ hq₀ hω₀₁ hSep hD
  have hClock := eventually_lsy_padded_native_label_primitive_clock hρ hω₁.le hℓ hε.le
  filter_upwards [hFrame,hRaw,hMargins,hCenterMargin,hAmplitude,hBracket,hClock]
    with n hFrame hRaw hMargins hCenterMargin hAmplitude hBracket hClock
  intro u G g s N M κ ρ₀ Cghost hG hGδ hg hReg hsLo hsHi hsω₀ hDiag ix hIx hRho
    iy center P t₁ time cutoff f ζx ζy Q _ R t htExact htShort htHi E m
  let Ω := (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n
  let QP := P.prod Q
  let _ : IsProbabilityMeasure (gaussianFrom u (s:ℝ)) := gaussianFrom_probability _ _
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast Nat.succ_pos n
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hM : 0 < M := by unfold M; positivity
  have hNM : N ≤ M := by unfold N M; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hM₂ : M ≤ 2*N := by unfold N M; push_cast; linarith only
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  have hκ₁ : κ ≤ 1 := (dysonPaddedEnergyScale_bounds n).2
  have hs : 0 < (s:ℝ) := (Real.rpow_pos_of_pos hN _).trans_le hsω₀
  have hG₁ : G ≤ 1 := hGδ.trans (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hδ.le))
  have ht0 : 0 < t.val := by
    apply pos_of_mul_pos_right _ hκ.le
    rw [htExact]
    exact Real.rpow_pos_of_pos hM _
  have hω₁₁ : ω₁ ≤ 1 := by linarith only [hω₀₁,hGap]
  obtain ⟨_,_,htMax⟩ := dysonPadded_native_nominal_elapsed_bounds n hω₁.le htExact
  have htMax' : t.val ≤ 2*N^(ω₁-1) := htMax.trans (mul_le_mul_of_nonneg_right
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hω₁₁)
    (Real.rpow_nonneg hN.le _))
  have hsG : (s:ℝ) ≤ G^2 := hsHi.trans (mul_le_of_le_one_left (sq_nonneg G)
    (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hδ.le)))
  have hsOne : (s:ℝ) ≤ 1 := hsG.trans (by simpa using pow_le_pow_left₀ hG.le hG₁ 2)
  have hGMin : N⁻¹ ≤ G^2 := by
    have h1 : N^(-1:ℝ) ≤ N^(ω₀-1) := Real.rpow_le_rpow_of_exponent_le hN₁
      (by linarith only [hGap,hω₁])
    rw [Real.rpow_neg_one] at h1
    exact h1.trans (hsω₀.trans hsG)
  have hEMargin : |E| ≤ G/8 := (hCenterMargin G hG hGMin).2
    u ix (s:ℝ) ((s:ℝ)+t.val) hs (by linarith only [t.property.1]) htHi
    (by rw [hIx,abs_zero]; positivity)
  let h : ℝ≥0 := ⟨9*t.val,by positivity⟩
  have hh : 0 < h := mul_pos (by norm_num) ht0
  have hExact : κ*(h:ℝ) = 9*t₁ := by
    change κ*(9*t.val) = _
    rw [mul_left_comm,htExact]
  let U : ℝ≥0 := ⟨κ,hκ.le⟩*h
  let aN := NNReal.coe_nonneg U
  let t₂ := M^(-(4*εa))*t₁
  let v : Icc (0:ℝ) (U:ℝ) := ⟨t₁,(Real.rpow_pos_of_pos hM _).le,by
    change t₁ ≤ κ*(h:ℝ)
    rw [hExact]
    exact le_mul_of_one_le_left (Real.rpow_nonneg hM.le _) (by norm_num)⟩
  let hT : Icc (0:ℝ) (h:ℝ) := ⟨t.val,t.property.1,by change t.val ≤ 9*t.val; linarith only [t.property.1]⟩
  obtain ⟨good,hGood,hGoodMass,lo,hi,x,y,hLH,hChart,Z,Γ,rates,hZ,hΓ,hRates,hTrack,hCenter,hLocal,hFlowMass,hCtrMass⟩ :=
    hFrame u G g s hG hGδ hg hReg hsLo hsHi hDiag (by simpa only [one_mul] using hsω₀)
      ix iy rfl hIx hRho R h hh htShort hExact
  obtain ⟨loN,hiN,hRanks,hBracketMass,hPosMass⟩ := hBracket
    u G g (s:ℝ) hG hG₁ hg hReg hDiag s.coe_nonneg hsOne ix t htMax'
      (hsLo.trans (by linarith only [t.property.1])) htHi hEMargin R
  obtain ⟨shiftGood,hShiftGood,hShiftMass,hShiftSmall⟩ := hAmplitude
    u G g (s:ℝ) hG hGδ hg hReg hsLo hsω₀ hsHi hDiag ix hIx hRho Q
  let energy (b : Bool) := if b then E else 0
  let observed (w : Ω) (b : Bool) := Γ (w,dysonPaddedEndpointLabel b) v
  let origin := dysonPaddedMiddle n
  let near := shortRangeIndexBlock origin ⌊M^(ω₁+εcut)⌋₊
  let start := DysonPaddedPairWindow.normalizedStartPair (center:=center)
    (outer:=2*N^(Cghost+200)) (gap:=N^5) (d:=dysonPaddedMatrixStarts) (fun _ => 0)
  let pShift (w : Ω) (i : Fin (2*n+1)) := ∑ j ∈ near,
    (M⁻¹*truncatedCauchyLabelDensity t₁.toNNReal ρ ((M^ωℓ*(M*(ρ:ℝ))⁻¹).toNNReal)
      (((i:ℝ)-(j:ℝ))/M))*(start true w j-start false w j)
  let nativeShift (w : Ω) := ζx w.1.1-ζy w.1.2
  let sites := shortRangeIndexBlock origin m
  let failBracket (b : Bool) : Set Ω := {w | ¬(N*(ρ:ℝ)*(R.nativePath b w t (loN b)-energy b)+N^β < -S ∧
    S < N*(ρ:ℝ)*(R.nativePath b w t (hiN b)-energy b)-N^β)}
  let failPos : Set Ω := {w | ∃ b i, N^(-100:ℝ) <
    |R.paddedEndpoint b w t (dysonPaddedRank (center b) i)-R.nativePath b w t i|}
  let failFlow : Set Ω := {w | w ∈ good ∧ ∃ r : Icc (0:ℝ) (U:ℝ), r.val ∈ Icc (t₁-t₂) (t₁+t₂) ∧
    ∃ i : Fin (2*n+1), Nat.dist i.val origin.val ≤ ⌊M^(ω₁+εa/4)⌋₊ ∧
      M^(-1-c) < |(Z (w,1) r i-Γ (w,1) r)-(Z (w,0) r i-Γ (w,0) r)-pShift w i|}
  let failCtr : Set Ω := {w | w ∈ good ∧ ∃ (b : Bool) (r : Icc (0:ℝ) (h:ℝ)),
    N^(-1-cNative) < |lsyPaddedCenterPhysical κ h aN (Γ (w,dysonPaddedEndpointLabel b)) r.val-
      (if b then freeClassicalLocation u ((s:ℝ)+r.val) ix else 0)|}
  let bad := shiftGoodᶜ ∪ (failBracket true ∪ (failBracket false ∪ (failPos ∪ (failFlow ∪ failCtr))))
  have hMassNM : M^(-D) ≤ N^(-D) := Real.rpow_le_rpow_of_nonpos hN hNM (neg_nonpos.mpr hD)
  have hBBr (b : Bool) : QP.real (failBracket b) ≤ N^(-D) := by
    unfold failBracket
    rw [hρ']
    exact hBracketMass b
  have hBFlow : QP.real failFlow ≤ N^(-D) := hFlowMass.trans hMassNM
  have hBCtr : QP.real failCtr ≤ N^(-D) := hCtrMass
  have hBPos : QP.real failPos ≤ N^(-D) := hPosMass
  have hBadMass : QP.real bad ≤ 7*N^(-D) := by
    have hU := (measureReal_union_le _ _).trans
      (add_le_add hShiftMass ((measureReal_union_le _ _).trans
        (add_le_add (hBBr true) ((measureReal_union_le _ _).trans
          (add_le_add (hBBr false) ((measureReal_union_le _ _).trans
            (add_le_add hBPos ((measureReal_union_le _ _).trans (add_le_add hBFlow hBCtr)))))))))
    exact hU.trans_eq (by ring)
  obtain ⟨common,hCommon,hInside,hDisjoint,_,hCommonMass⟩ :=
    exists_measurable_commonGood_of_ae_restrict QP (good:=good) (bad:=bad)
      hGood.nullMeasurableSet (Properties:=fun _ => True) (ae_of_all _ fun _ => trivial)
  have hMass : QP.real commonᶜ ≤ 8*N^(-D) :=
    hCommonMass.trans ((add_le_add (hGoodMass.trans hMassNM) hBadMass).trans_eq (by ring))
  let pErr : ℝ≥0 := (N^(-100:ℝ)).toNNReal
  let cErr : ℝ≥0 := (κ*N^(-1-cNative)).toNNReal
  let eFlow : ℝ≥0 := (M^(-1-c)).toNNReal
  let eShift : ℝ≥0 := (Cshift*M^(-d)).toNNReal
  have hpErr : (pErr:ℝ) = N^(-100:ℝ) := Real.coe_toNNReal _ (by positivity)
  have hcErr : (cErr:ℝ) = κ*N^(-1-cNative) := Real.coe_toNNReal _ (by positivity)
  have heFlow : (eFlow:ℝ) = M^(-1-c) := Real.coe_toNNReal _ (by positivity)
  have heShift : (eShift:ℝ) = Cshift*M^(-d) := Real.coe_toNNReal _ (by positivity)
  obtain ⟨hTime,hTimeCut,hRadius,_,_,_,hRadiusEq,hPrimitiveEq⟩ := hClock
  have hTimePos : 0 < time := (Real.rpow_pos_of_pos hN _).trans_le hTime
  have hF : Continuous f := continuous_goeShiftRawHeatProfileTest hTimePos hρ (hTimePos.trans_le hTimeCut) _
  have hZetaX : Continuous ζx := continuous_finsetSum _ fun i _ => (hF.comp
    ((continuous_apply i).comp (continuous_ascendingGOEEigenvalues (n+1)))).sub continuous_const
  have hZetaY : Continuous ζy := continuous_finsetSum _ fun i _ => (hF.comp
    ((continuous_apply i).comp (continuous_ascendingGOEEigenvalues (n+1)))).sub continuous_const
  have hZeta : Measurable nativeShift :=
    (hZetaX.measurable.comp (measurable_fst.comp measurable_fst)).sub
      (hZetaY.measurable.comp (measurable_snd.comp measurable_fst))
  have hYLaw := DysonPaddedPairWindow.hasLaw_native_matrixEndpoints u s R t
  have hTaken : (DysonPaddedPairWindow.normalizedTime n t).val = v.val := htExact
  have hvBand : v.val ∈ Icc (t₁-t₂) (t₁+t₂) := by
    have hn : 0 ≤ t₂ := by unfold t₂; positivity
    change t₁-t₂ ≤ t₁ ∧ t₁ ≤ t₁+t₂
    exact ⟨by linarith only [hn],by linarith only [hn]⟩
  obtain ⟨hFitL,hFitR⟩ := hMargins.1
  have hSource : (1/2)*M^(ω₀-1) ≤ κ*(s:ℝ) := by
    simpa only [one_mul] using (dysonPadded_clock_power_bounds n (K:=2) (τ:=1) (by norm_num)
      zero_le_one hω₀₁ hω₁.le (by simpa only [one_mul] using hsω₀) htMax').1
  let Rphys := (t₁*M^ε/κ)/(ρ:ℝ)
  have hRoom : 2*(κ*Rphys)+M^(sigma/2-1) ≤ margin*(κ*G) := by
    rw [hRadiusEq]
    have heq : t₁*M^ε = M^(ω₁+ε-1) := by
      unfold t₁
      rw [← Real.rpow_add hM,show ω₁-1+ε=ω₁+ε-1 by ring]
    rw [heq]
    exact hMargins.2 G (s:ℝ) hG hsG hSource
  obtain ⟨l,Ustep,B₁,B₂,hl,hUstep,hB₁,hB₁small,hB₂,hSmooth⟩ := hChart.smooth_chart
  have hSmooth' := hSmooth.mono_secondEnvelope (show 0 ≤ κ*(s:ℝ) by positivity) hB₁small
  rw [← hρ'] at hSmooth'
  have hAnchors (b : Bool) :
      (if b then x else y) lo ≤ -(margin*(κ*G)) ∧ margin*(κ*G) ≤ (if b then x else y) hi := by
    cases b
    · change y lo ≤ -(margin*(κ*G)) ∧ margin*(κ*G) ≤ y hi
      simpa only [affineSpectralPosition,zero_mul,add_zero] using
        hChart.endpoints 0 (left_mem_Icc.2 zero_le_one)
    · change x lo ≤ -(margin*(κ*G)) ∧ margin*(κ*G) ≤ x hi
      simpa only [affineSpectralPosition,one_mul,add_sub_cancel] using
        hChart.endpoints 1 (right_mem_Icc.2 zero_le_one)
  have hPath : ∀ᵐ w ∂QP.restrict common,
      |nativeShift w| ≤ N^β ∧
      (∀ b, N*(ρ:ℝ)*(R.nativePath b w t (loN b)-energy b)+N^β < -S ∧
        S < N*(ρ:ℝ)*(R.nativePath b w t (hiN b)-energy b)-N^β) ∧
      (∀ b i, (dysonPaddedRank (center b)) i ∈ sites →
        |R.paddedEndpoint b w t (dysonPaddedRank (center b) i)-R.nativePath b w t i| ≤ (pErr:ℝ)) ∧
      (∀ b, |observed w b-κ*energy b| ≤ (cErr:ℝ)) ∧
      (∀ j ∈ sites, |(R.normalizedTraceTrack (fun _ => 0) w (dysonPaddedEndpointLabel true).val
          (DysonPaddedPairWindow.normalizedTime n t).val j-observed w true)-
        (R.normalizedTraceTrack (fun _ => 0) w (dysonPaddedEndpointLabel false).val
          (DysonPaddedPairWindow.normalizedTime n t).val j-observed w false)-pShift w j| ≤ eFlow) ∧
      (∀ j ∈ sites, |M*(ρ:ℝ)*pShift w j-nativeShift w| ≤ eShift) := by
    apply ae_restrict_of_forall_mem hCommon
    intro w hw
    have hwGood := hInside hw
    have hwBad := Set.disjoint_left.mp hDisjoint hw
    have hwShift : w ∈ shiftGood := of_not_not (fun hn => hwBad (Or.inl hn))
    refine ⟨(abs_sub _ _).trans (hShiftSmall w hwShift),?_,?_,?_,?_,?_⟩
    · intro b
      apply of_not_not
      intro h
      cases b
      · exact hwBad (Or.inr (Or.inr (Or.inl h)))
      · exact hwBad (Or.inr (Or.inl h))
    · intro b i hi
      rw [hpErr]
      exact le_of_not_gt fun he => hwBad (Or.inr (Or.inr (Or.inr (Or.inl ⟨b,i,he⟩))))
    · intro b
      have he : |lsyPaddedCenterPhysical κ h aN (Γ (w,dysonPaddedEndpointLabel b)) hT.val-energy b| ≤
          N^(-1-cNative) := le_of_not_gt fun h => hwBad
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hwGood,b,hT,h⟩)))))
      have hCenterEq : lsyPaddedCenterPhysical κ h aN (Γ (w,dysonPaddedEndpointLabel b)) hT.val =
          observed w b/κ := by
        have hProj : projIcc 0 (U:ℝ) aN (κ*hT.val) = v := by
          have htime : κ*hT.val = v.val := htExact
          rw [htime,projIcc_of_mem aN v.property]
        exact congrArg (fun z : Icc (0:ℝ) (U:ℝ) => Γ (w,dysonPaddedEndpointLabel b) z/κ) hProj
      rw [hCenterEq] at he
      have heq : observed w b-κ*energy b = κ*(observed w b/κ-energy b) := by field_simp
      rw [hcErr,heq,abs_mul,abs_of_pos hκ]
      exact mul_le_mul_of_nonneg_left he hκ.le
    · intro j hj
      have hAbs := shortRange_lsy_native_observed_rank_le_padded_power hq.le
        (show q ≤ ω₁+εa/4 by dsimp only [εobs] at hqObs; linarith only [hqObs,hω₁,hεa]) hj
      have hDist : Nat.dist j.val origin.val ≤ ⌊M^(ω₁+εa/4)⌋₊ := by
        have hd := abs_flatParticleGrid_sub 0 1 (by norm_num) j origin
        simp only [flatParticleGrid,mul_one,zero_add,one_mul] at hd
        rw [hd] at hAbs
        exact Nat.le_floor hAbs
      have hv : |(Z (w,1) v j-Γ (w,1) v)-(Z (w,0) v j-Γ (w,0) v)-pShift w j| ≤ M^(-1-c) :=
        le_of_not_gt fun he => hwBad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hwGood,v,hvBand,j,hDist,he⟩)))))
      rw [heFlow,hTaken,← hTrack w (dysonPaddedEndpointLabel true) v,
        ← hTrack w (dysonPaddedEndpointLabel false) v]
      unfold observed
      change |(Z (w,1) v j-Γ (w,1) v)-(Z (w,0) v j-Γ (w,0) v)-pShift w j| ≤ _
      exact hv
    · intro i hiSite
      have hNear (j : Fin (2*n+1)) (hj : j ∈ near) : (j:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ) := by
        have hDist : Nat.dist origin.val j.val ≤ ⌊M^(ω₁+εcut)⌋₊ := (Finset.mem_filter.mp hj).2
        rw [Nat.dist_comm] at hDist
        exact hChart.core_interior w hwGood j (hDist.trans (Nat.floor_mono
          (Real.rpow_le_rpow_of_exponent_le (hN₁.trans hNM) (hCutℓ.trans hℓA).le)))
      have hMatch : M^(sigma/2-1) ≤ 1*M^(ξ-1) := by
        rw [one_mul]
        exact Real.rpow_le_rpow_of_exponent_le (hN₁.trans hNM) (sub_le_sub_right hMatchExp _)
      have hObs := shortRange_lsy_native_observed_rank_le_padded_power hq.le hqObs hiSite
      rw [heShift]
      exact hRaw u hs hG₁ center (2*N^(Cghost+200)) (N^5) lo hi hLH.le x y hChart.native
        hSmooth' hSource hNear hFitL hFitR (by positivity) hRoom hAnchors w
        (hChart.ordered_start w hwGood) (hChart.match_start w hwGood) hMatch i hObs
  have hCompare := R.norm_factorialTest_sub_integral_native_shift_band_le_of_padded_good t hYLaw.1
    loN hiN (ρ:ℝ) hρ₀.le energy observed (fun _ => pErr) (fun _ => cErr) pShift nativeShift hZeta.aemeasurable
    (N^β) eFlow eShift hLip hB hSupport (fun b => (hRanks b).1) (fun b => (hRanks b).2.1) hCommon hPath
  have hCtrPower : (cErr:ℝ) ≤ Ccenter*M^(-1-cNative) := by
    have hx := Real.rpow_le_rpow_of_nonpos hM hM₂ (by linarith only [hcNative] : -1-cNative ≤ 0)
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hN.le] at hx
    have hCpos : 0 < Ccenter := by unfold Ccenter; positivity
    have hCinv : Ccenter*2^(-1-cNative) = 1 := by
      unfold Ccenter
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),show 1+cNative+(-1-cNative)=0 by ring,Real.rpow_zero]
    have hx' := mul_le_mul_of_nonneg_left hx hCpos.le
    rw [← mul_assoc,hCinv,one_mul] at hx'
    rw [hcErr]
    exact (mul_le_of_le_one_left (by positivity) hκ₁).trans hx'
  have hθc : θ ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hθd : θ ≤ d := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθn : θ ≤ cNative := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hErr := lsy_padded_native_endpoint_error_le_power (n:=n) (θ:=θ) hρ₀.le zero_le_one hCshift.le
    (show 0 ≤ Ccenter by positivity) hθc hθd hθn (min_le_left _ _) hθ.le
    (fun _ => (pErr:ℝ)) (fun _ => (cErr:ℝ)) (fun _ => hpErr.le) (fun _ => hCtrPower)
    (show (eFlow:ℝ) ≤ 1*M^(-1-c) by rw [heFlow,one_mul]) heShift.le
  let err := M*(ρ:ℝ)*(eFlow:ℝ)+(eShift:ℝ)+N*(ρ:ℝ)*((pErr:ℝ)+(pErr:ℝ))+
    M*(ρ:ℝ)*((cErr:ℝ)+(cErr:ℝ))
  have hErr' : err ≤ C*N^(-θ) := by
    rw [mul_one] at hErr
    exact hErr
  have he : 0 ≤ err := add_nonneg
    (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hM.le hρ₀.le) eFlow.coe_nonneg) eShift.coe_nonneg)
      (mul_nonneg (mul_nonneg hN.le hρ₀.le) (add_nonneg pErr.coe_nonneg pErr.coe_nonneg)))
    (mul_nonneg (mul_nonneg hM.le hρ₀.le) (add_nonneg cErr.coe_nonneg cErr.coe_nonneg))
  have hBudget := factorialCoupling_error_le_power_majorant (k:=k) (q:=q) (γ:=θ) (D:=D)
    (K:=(L:ℝ)) (P:=8) (A:=3) hN (Nat.cast_nonneg _) he
    L.coe_nonneg ((norm_nonneg _).trans (hB 0)) (hRanks false).2.2 hErr' hMass
  refine ⟨loN false,hiN false,(hRanks false).1,(hRanks false).2.1,?_⟩
  have hFinal := hCompare.trans (hBudget.trans_eq (by ring :
    3^k*(L:ℝ)*C*N^(q*(k:ℝ)-θ)+2*B*8*N^((k:ℝ)-D) =
    3^k*(L:ℝ)*C*N^(q*(k:ℝ)-θ)+16*B*N^((k:ℝ)-D)))
  change ‖factorialTest (gaussianFrom u ((s:ℝ)+t.val)) E (ρ:ℝ) F-
    (∫ w, ∑ j ∈ orderedFactorialBand k (Finset.Icc (loN false) (hiN false)),
      F (fun i => N*(ρ:ℝ)*(R.nativePath false w t (j i)-0)+(ζx w.1.1-ζy w.1.2)) ∂QP)‖ ≤ _ at hFinal
  simpa only [sub_zero,← add_sub_assoc] using hFinal

end LevyProbe
