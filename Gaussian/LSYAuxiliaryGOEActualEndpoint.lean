module

public import Gaussian.LSYAuxiliaryGOEParabolic
public import Gaussian.LSYAuxiliaryGOESelectedRawShift
public import Gaussian.LSYAuxiliaryGOEShiftRadius
public import Gaussian.LSYAuxiliaryGOEGhostSplice
public import Gaussian.LSYAuxiliaryGOEUnfoldingPowers
public import Gaussian.DysonPaddedGOEReferenceLaw
public import Gaussian.LSYAuxiliaryGOEEndpointTrace

/-! Native additive endpoints of the independent auxiliary GOE comparison. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal unitInterval BigOperators

namespace LevyProbe

/-- The two native GOE endpoints, same native cutoff shifts, and exact
reference law used in the auxiliary fixed-energy comparison. -/
def LSYAuxiliaryGOEActualEndpoint (ω₀ ω₁ D : ℝ) : Prop :=
  let εa := min (ω₁/120) ((ω₀/2-ω₁)/64)
  let ωℓ := ω₁+3*εa
  let ε := εa/4
  let εobs := εa/8
  0 < εobs ∧ εobs+ω₁ < 1 ∧
  ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ᶠ n : ℕ in atTop,
    let N := ((n+1:ℕ):ℝ)
    let M := ((2*n+1:ℕ):ℝ)
    let κ := dysonPaddedEnergyScale n
    let h := M^(ω₁-1)/κ
    let ρ := (semicircleDensity 0).toNNReal
    let cutoff := (M^ωℓ*(M*(ρ:ℝ))⁻¹/κ).toNNReal
    let rLab := h*M^ε
    let test := goeShiftRawHeatProfileTest h.toNNReal ρ cutoff rLab
    let ζ (d : Fin (n+1) → ℝ) := ∑ j, (test (d j)-test (lsyGOEClassicalLocation j))
    let i₀ : Fin (n+1) := ⟨n/2,by omega⟩
    let Seed := UpperEntries (n+1) × UpperEntries (n+1)
    let Ω := Seed × DysonPaddedBrownianSamples n
    let P := (goe (n+1)).prod (goe (n+1))
    ∃ hh : h ∈ Icc (0:ℝ) 1, ∃ Q : Measure (DysonPaddedBrownianSamples n), ∃ _hQ : IsProbabilityMeasure Q,
    ∃ R : DysonPaddedPairWindow P Q 1 (fun _ => i₀) (2*N^(205:ℝ)) (N^5) dysonPaddedMatrixStarts,
    ∃ good : Set Ω,
      let QP := P.prod Q
      let Z (w : Ω) := R.nativePath true w ⟨h,hh⟩
      let Y (w : Ω) := R.nativePath false w ⟨h,hh⟩
      let ζZ (w : Ω) := ζ (ascendingGOEEigenvalue w.1.1)
      let ζY (w : Ω) := ζ (ascendingGOEEigenvalue w.1.2)
      Measurable ζ ∧ MeasurableSet good ∧ QP.real goodᶜ ≤ N^(-D) ∧
      IndepFun ζZ (fun w => (ζY w,Y w)) QP ∧
      HasLaw (fun w => (ζY w,Y w)) ((dysonReferenceGOEEndpointLaw (n+1) h).map (fun v => (ζ v.1,v.2))) QP ∧
      HasLaw Z (((goe (n+1)).map ascendingGOEEigenvalue).map (fun d => dysonOUScale h • d)) QP ∧
      ∀ w ∈ good, ∀ j : Fin (n+1), |(j:ℝ)-(i₀:ℝ)| ≤ N^εobs →
        |N*(ρ:ℝ)*Z w j-(N*(ρ:ℝ)*Y w j+(ζZ w-ζY w))| ≤ N^(-d) ∧
        |N*(ρ:ℝ)*Z w j| ≤ C*N^εobs

set_option maxHeartbeats 1600000 in
/-- The genuine auxiliary native GOE comparison, endpoint law and
independence hold on one common measurable good event. -/
theorem exists_eventually_lsy_auxiliaryGOE_actualEndpoint {ω₀ ω₁ D : ℝ}
    (hω₀ : ω₀ < 1) (hω₁ : 0 < ω₁) (hSep : ω₁ < ω₀/2) (hD : 0 ≤ D) :
    LSYAuxiliaryGOEActualEndpoint ω₀ ω₁ D := by
  unfold LSYAuxiliaryGOEActualEndpoint
  intro εa ωℓ ε εobs
  let εcut := εa/2
  let εb := εa/4
  let e := (ω₀/2-ω₁)/2
  let δ := min (ω₀/8) ((1-ω₀)/8)
  let ωA := (ωℓ+ω₀/2)/2
  let η := min εa (ωA-ωℓ)/256
  let ξ := η/2
  let tracePower := min (ξ/4) e
  let c₀ := 1/(2*Real.pi)
  let C₀ := 1/Real.pi
  let a := c₀/(32*C₀)
  let B₁ := 1/c₀^3
  let ρ := (semicircleDensity 0).toNNReal
  obtain ⟨hεa,hεa₁,hℓ,_,hAW,hW₀,_,hη,hξ,_,hξ₄,_,_,hεb,_,_,_,hEntry,hNear,hNearA,_,_,_,_,_⟩ :=
    lsy_native_strict_endpoint_powers hω₀.le hω₁ hSep
  change 0 < εa at hεa
  change εa ≤ ω₁/60 at hεa₁
  change ω₁ < ωℓ at hℓ
  change ωA < (ωA+ω₀/2)/2 at hAW
  change (ωA+ω₀/2)/2 < ω₀/2 at hW₀
  change 0 < η at hη
  change 0 < ξ at hξ
  change ξ < 1/4 at hξ₄
  change 0 < εb at hεb
  change ω₁+εcut < ωA-εa/2 at hNearA
  have hεobs : 0 < εobs := by dsimp [εobs]; positivity
  have hεobs₁ : εobs+ω₁ < 1 := by dsimp [εobs]; linarith only [hεa₁,hSep,hω₀]
  have hδ : 0 ≤ δ := le_min (by linarith only [hSep,hω₁]) (by linarith only [hω₀])
  have hδ₁ : δ < 1/2 := (min_le_left _ _).trans_lt (by linarith only [hω₀])
  have hξsmall : ξ ≤ εa/512 := by
    have h := min_le_left εa (ωA-ωℓ)
    dsimp only [ξ,η]
    linarith only [h]
  have hξobs : ξ ≤ εobs := by dsimp [εobs]; linarith only [hξsmall,hεa]
  have hTrace : tracePower/2 ≤ ξ := by
    have h := min_le_left (ξ/4) e
    dsimp [tracePower]
    linarith only [h,hξ]
  have hRefGap : ε < ω₀-2*(ω₁+ε) := by
    have h := min_le_right (ω₁/120) ((ω₀/2-ω₁)/64)
    dsimp [ε]
    linarith only [h,hSep]
  have hWindow : 2*(ω₁+εcut) ≤ ω₀ := by
    have hAux : (ωA+ω₀/2)/2 < ω₀/2 := hW₀
    linarith only [hNearA,hAux,hAW,hεa]
  have hεTime : ω₁+ε < 1/2 := by
    dsimp only [εcut] at hWindow
    dsimp only [ε]
    linarith only [hWindow,hω₀,hεa]
  have hρ : 0 < ρ := Real.toNNReal_pos.mpr (by rw [semicircleDensity_zero]; positivity)
  obtain ⟨Arow,cRow,hArow,hcRow,hRaw⟩ := exists_eventually_lsy_auxiliaryGOE_selectedRawShift (ρ:=ρ)
    (B₁:=B₁) (τ:=1/2) (Cmatch:=1) (ω₀:=ω₀) (ω₁:=ω₁) (ωℓ:=ωℓ)
    (ε:=ε) (εcut:=εcut) (ξ:=ξ) (εobs:=εobs) hρ
    (by dsimp [B₁,c₀]; positivity) (by norm_num) (by norm_num) hω₁ hℓ
    (by dsimp [ε]; positivity) (by dsimp [ε,εcut]; linarith only [hεa]) hξ.le
    (by dsimp [ε]; linarith only [hξsmall,hεa]) (by dsimp [εobs]; linarith only [hξsmall,hεa₁,hω₁])
    (by dsimp [ε]; linarith only [hξsmall,hεa₁,hω₁]) hRefGap hWindow
  have hParabolic := exists_eventually_lsy_auxiliaryGOE_parabolic hω₀ hω₁ hSep hD
  unfold LSYAuxiliaryGOEParabolic at hParabolic
  obtain ⟨Cpar,cPar,hCpar,hcPar,hParabolic⟩ := hParabolic
  let A := (ρ:ℝ)+Arow
  let γ := min cPar cRow
  obtain ⟨d,hd,hPower⟩ := exists_eventually_lsy_auxiliaryGOE_unfoldingError
    (A:=A) (C:=Cpar) (γ:=γ) (e:=e) (ω₀:=ω₀) (ω₁:=ω₁)
    (show 0 ≤ (ρ:ℝ) from NNReal.coe_nonneg ρ) (by dsimp [A]; positivity) hCpar
    (lt_min hcPar hcRow) (by dsimp [e]; linarith only [hSep])
  have hRoom := eventually_lsy_auxiliaryGOE_rawShift_room (δ:=δ) (β:=tracePower/2) (ω₁:=ω₁) (ε:=ε) (a:=a)
    hδ hδ₁ (by linarith only [hTrace,hξ₄]) hεTime (show 0 < (ρ:ℝ) from hρ) (by dsimp [a,c₀,C₀]; positivity)
  let Camp := 2*(1+2*(ρ:ℝ)*(Cpar+1))
  have hCamp : 0 < Camp := by dsimp [Camp]; positivity
  refine ⟨hεobs,hεobs₁,Camp,d,hCamp,hd,?_⟩
  filter_upwards [hParabolic,hRaw,hPower,hRoom,eventually_measureReal_lsy_auxiliaryGOE_normalized_splice (D+2),
    eventually_ge_atTop (1:ℕ)] with n hParabolic hRaw hPower hRoom hSplice hn
  intro N M κ h ρ₀ cutoff rLab test ζ i₀ Seed Ω P
  let t₁ := M^(ω₁-1)
  let T := 9*t₁/κ
  let S := κ*T
  let origin := dysonPaddedMiddle n
  let p := if Even (n+1) then (1:ℝ) else 1/2
  let G := N^(-δ)
  let t₀ := N^(ω₀-1)
  let outer := 2*N^(205:ℝ)
  let gap := N^5
  have hN₂ : 2 ≤ N := by dsimp only [N]; exact_mod_cast (by omega : 2 ≤ n+1)
  have hN : 0 < N := (by norm_num : (0:ℝ)<2).trans_le hN₂
  have hM : 0 < M := Nat.cast_pos.mpr (Nat.succ_pos (2*n))
  have hM₁ : 1 ≤ M := Nat.one_le_cast.mpr (Nat.succ_pos (2*n))
  have hN₁ : 1 ≤ N := le_trans (by norm_num : (1:ℝ) ≤ 2) hN₂
  have hNM : N ≤ M := by unfold N M; push_cast; linarith
  have hMN : M ≤ 2*N := by unfold N M; push_cast; linarith
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  have hρ₀ : 0 < ρ₀ := hρ
  have hρc : (ρ₀:ℝ) = semicircleDensity 0 := Real.coe_toNNReal _ (semicircleDensity_nonneg 0)
  have hG₁ : G ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hδ)
  obtain ⟨Q,hQ,R,lo₀,hi₀,f,base,Γ,hLo,hHi,hf,hΓ,hBase,hLow,hTquarter,hFL,hFR,hSmooth,
    hFitL,hFitR,hNearChart,hBaseTail,hRank,hData,hCenter,hAlpha⟩ := hParabolic
  let _ := hQ
  let QP := P.prod Q
  let lo := dysonPaddedRank i₀ lo₀
  let hi := dysonPaddedRank i₀ hi₀
  have hCut : lo ≤ hi := (hLo.trans hHi).le
  let F := dysonPaddedLabel i₀ f
  let X₀ := DysonPaddedPairWindow.normalizedStartPair
    (center:=fun _ => i₀) (outer:=outer) (gap:=gap) (d:=dysonPaddedMatrixStarts) (fun _ => 0)
  let X (w : Ω) (b : Bool) (s : ℝ) := R.normalizedTraceTrack (fun _ => 0) w (dysonPaddedEndpointLabel b).val s
  have hh₀ : 0 < h := div_pos (Real.rpow_pos_of_pos hM _) hκ
  have hhT : h ≤ T := by
    change t₁/κ ≤ 9*t₁/κ
    exact div_le_div_of_nonneg_right (by linarith only [show 0 ≤ t₁ by positivity]) hκ.le
  have hκt : κ*h = t₁ := by
    change κ*(t₁/κ) = t₁
    rw [← mul_div_assoc,mul_comm κ t₁,mul_div_cancel_right₀ _ hκ.ne']
  have hh : h ∈ Icc (0:ℝ) 1 := ⟨hh₀.le,hhT.trans (hTquarter.trans (by norm_num))⟩
  let u : Icc (0:ℝ) 1 := ⟨h,hh⟩
  let t : Icc (0:ℝ) S := ⟨t₁,by positivity,by rw [← hκt]; exact mul_le_mul_of_nonneg_left hhT hκ.le⟩
  let Z (w : Ω) := R.nativePath true w u
  let Y (w : Ω) := R.nativePath false w u
  let ζZ (w : Ω) := ζ (ascendingGOEEigenvalue w.1.1)
  let ζY (w : Ω) := ζ (ascendingGOEEigenvalue w.1.2)
  let near := shortRangeIndexBlock origin ⌊M^(ω₁+εcut)⌋₊
  let paddedCut := (M^ωℓ*(M*(ρ₀:ℝ))⁻¹).toNNReal
  let Q₀ (i j : Fin (2*n+1)) := M⁻¹*truncatedCauchyLabelDensity t₁.toNNReal ρ₀ paddedCut (((i:ℝ)-(j:ℝ))/M)
  let badCenter : Set Ω := {w | w ∈ base ∧ ∃ b : Bool, ∃ s : Icc (0:ℝ) S,
    Cpar*M^(e+ω₁-1-ω₀/2) < |Γ (w.1,dysonPaddedEndpointLabel b) origin s|}
  let badAlpha : Set Ω := {w | w ∈ base ∧ ∃ i : Fin (2*n+1), Nat.dist i.val origin.val ≤ ⌊M^(ω₁+εb)⌋₊ ∧
    M^(-1-cPar) < |(X w true t₁ i-Γ (w.1,1) origin t)-(X w false t₁ i-Γ (w.1,0) origin t)-
      ∑ j ∈ near, Q₀ i j*(X₀ true w j-X₀ false w j)|}
  let badSplice : Set Ω := {w | ∃ (b : Bool) (s : Icc (0:ℝ) 1) (j : Fin (n+1)),
    N^(-100:ℝ) < |κ*R.nativePath b w s j-X w b (κ*s.val) (dysonPaddedRank i₀ j)|}
  have hNeg : -(D+2) ≤ 0 := by linarith only [hD]
  have hPowNM : M^(-(D+2)) ≤ N^(-(D+2)) := Real.rpow_le_rpow_of_nonpos hN hNM hNeg
  have hCenterProb : QP.real badCenter ≤ N^(-(D+2)) := hCenter.trans hPowNM
  have hAlphaProb : QP.real badAlpha ≤ N^(-(D+2)) := hAlpha.trans hPowNM
  have hSpliceProb : QP.real badSplice ≤ N^(-(D+2)) := hSplice R
  obtain ⟨good,hGood,hSub,hDisj,_,hTail⟩ := exists_measurable_commonGood_of_ae_restrict (bad:=badCenter∪(badAlpha∪badSplice))
    QP hBase.nullMeasurableSet (Properties:=fun _ => True) (.of_forall fun _ => trivial)
  have hTotal : QP.real goodᶜ ≤ N^(-D) := by
    have hBound := hTail.trans (add_le_add (hBaseTail.trans hPowNM)
      ((measureReal_union_le _ _).trans (add_le_add hCenterProb
        ((measureReal_union_le _ _).trans (add_le_add hAlphaProb hSpliceProb)))))
    refine hBound.trans ?_
    rw [show N^(-(D+2)) = N^(-D)/N^2 by rw [show -(D+2) = -D-2 by ring,Real.rpow_sub hN,Real.rpow_two],
      ← add_div,← add_div,← add_div,div_le_iff₀ (sq_pos_of_pos hN)]
    have h4 : (4:ℝ) ≤ N^2 := by simpa only [show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hN₂ 2
    have heq : N^(-D)+(N^(-D)+(N^(-D)+N^(-D))) = 4*N^(-D) := by ring
    rw [heq,mul_comm (N^(-D)) (N^2)]
    exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hN.le _)
  have hCutoff : 0 < cutoff := Real.toNNReal_pos.mpr (div_pos
    (mul_pos (Real.rpow_pos_of_pos hM _) (inv_pos.mpr (mul_pos hM (show 0 < (ρ₀:ℝ) from hρ₀)))) hκ)
  have hTest : Continuous test := continuous_goeShiftRawHeatProfileTest (Real.toNNReal_pos.mpr hh₀) hρ₀ hCutoff rLab
  have hζ : Measurable ζ := (continuous_finsetSum _ fun j _ =>
    (hTest.comp (continuous_apply j)).sub continuous_const).measurable
  have hζMat : Measurable (fun D : UpperEntries (n+1) => ζ (ascendingGOEEigenvalue D)) :=
    hζ.comp (continuous_ascendingGOEEigenvalues _).measurable
  refine ⟨hh,Q,hQ,R,good,hζ,hGood,hTotal,
    R.indepFun_firstShift_GOEShift_nativeEndpoint (fun D => ζ (ascendingGOEEigenvalue D))
      (fun D => ζ (ascendingGOEEigenvalue D)) hζMat hζMat u,
    R.hasLaw_nativeReferenceGOEShiftEndpoint hζ u,R.hasLaw_auxiliary_nativeScaledGOEEndpoint true u,?_⟩
  intro w hw j hj
  have hBaseMem := hSub hw
  let i := dysonPaddedRank i₀ j
  have hCenterRank : dysonPaddedRank i₀ i₀ = origin := dysonPaddedRank_self_eq_middle i₀
  have hRankEq : (i:ℝ)-(origin:ℝ) = (j:ℝ)-(i₀:ℝ) := by
    have h := dysonPaddedRank_real_sub i₀ j
    have h₀ := dysonPaddedRank_real_sub i₀ i₀
    rw [hCenterRank] at h₀
    change (dysonPaddedRank i₀ j:ℝ)-(origin:ℝ) = _
    linarith only [h,h₀]
  have hJ : |(i:ℝ)-(origin:ℝ)| ≤ M^εobs := by
    rw [hRankEq]
    exact hj.trans (Real.rpow_le_rpow hN.le hNM hεobs.le)
  have hIobs : |(i:ℝ)-(origin:ℝ)| ≤ M^(ω₀/2) := hJ.trans
    (Real.rpow_le_rpow_of_exponent_le hM₁ (by dsimp [εobs]; linarith only [hεa₁,hSep,hω₁]))
  have hDist : Nat.dist i.val origin.val ≤ ⌊M^(ω₁+εb)⌋₊ := by
    apply Nat.le_floor
    have hE : (Nat.dist i.val origin.val:ℝ) = |(i:ℝ)-(origin:ℝ)| := by
      by_cases h : i.val ≤ origin.val
      · have hh : (i:ℝ) ≤ (origin:ℝ) := by exact_mod_cast h
        rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr hh),neg_sub]
      · have h' : origin.val ≤ i.val := le_of_not_ge h
        have hh : (origin:ℝ) ≤ (i:ℝ) := by exact_mod_cast h'
        rw [Nat.dist_eq_sub_of_le_right h',Nat.cast_sub h',abs_of_nonneg (sub_nonneg.mpr hh)]
    rw [hE]
    exact hJ.trans (Real.rpow_le_rpow_of_exponent_le hM₁ (by dsimp [εobs,εb]; linarith only [hεa,hω₁]))
  have hCE (b : Bool) : |Γ (w.1,dysonPaddedEndpointLabel b) origin t| ≤ Cpar*M^(e+ω₁-1-ω₀/2) := by
    exact le_of_not_gt fun h => Set.disjoint_left.mp hDisj hw (Or.inl ⟨hBaseMem,b,t,h⟩)
  have hSE (b : Bool) : |κ*R.nativePath b w u j-X w b t₁ i| ≤ N^(-100:ℝ) := by
    apply le_of_not_gt
    intro h
    have hKu : κ*u.val = t₁ := hκt
    exact Set.disjoint_left.mp hDisj hw (Or.inr (Or.inr ⟨b,u,j,by rwa [hKu]⟩))
  let z₁ := X w true t₁ i
  let z₀ := X w false t₁ i
  let Γ₁ := Γ (w.1,1) origin t
  let Γ₀ := Γ (w.1,0) origin t
  let row := ∑ j ∈ near, Q₀ i j*(X₀ true w j-X₀ false w j)
  have hAlphaE : |(z₁-Γ₁)-(z₀-Γ₀)-row| ≤ M^(-1-cPar) := by
    exact le_of_not_gt fun h => Set.disjoint_left.mp hDisj hw (Or.inr (Or.inl ⟨hBaseMem,i,hDist,h⟩))
  let Er := M^(tracePower/2-1)
  have hEr : Er ≤ M^(ξ-1) := Real.rpow_le_rpow_of_exponent_le hM₁ (sub_le_sub_right hTrace _)
  have hRoom' : 2*(κ*((t₁*M^ε/κ)/(ρ₀:ℝ)))+Er ≤ a*(κ*G) := by
    calc
      _ = 2*(t₁*M^ε/(ρ₀:ℝ))+Er := by
        have he : κ*((t₁*M^ε/κ)/(ρ₀:ℝ)) = t₁*M^ε/(ρ₀:ℝ) := by
          rw [← mul_div_assoc,← mul_div_assoc,show κ*(t₁*M^ε) = (t₁*M^ε)*κ by ring,
            mul_div_cancel_right₀ _ hκ.ne']
        rw [he]
      _ ≤ _ := hRoom
  have hChart : LSYMixedInterpolationChartData lo hi origin (fun _ => F) (κ*t₀)
      (1/C₀) (1/c₀) B₁ ((3+C₀)/c₀^5) (ρ₀:ℝ) := by
    rw [hρc]
    exact hSmooth
  have hRawE := hRaw (s:=t₀) (G:=G) hG₁ i₀ lo₀ hi₀ outer gap f hCut hRank
    hChart hLow hNearChart hFitL hFitR
    (by positivity : 0 ≤ Er) hRoom' hFL hFR w (fun b => (hData w hBaseMem b).2.2.1)
    (fun b => (hData w hBaseMem b).2.2.2.1) (by simpa only [one_mul] using hEr) i hJ
  have hLab : t₁*M^ε/κ = rLab := by change t₁*M^ε/κ = (t₁/κ)*M^ε; ring
  have hRowE : |M*(ρ₀:ℝ)*row-(ζZ w-ζY w)| ≤ Arow*M^(-cRow) := by
    let φ := goeShiftRawHeatProfileTest h.toNNReal ρ₀ cutoff (t₁*M^ε/κ)
    change |M*(ρ₀:ℝ)*row-((∑ j : Fin (n+1),
      (φ (dysonPaddedMatrixStarts true w.1 j)-φ (lsyGOEClassicalLocation j)))-
      (∑ j : Fin (n+1), (φ (dysonPaddedMatrixStarts false w.1 j)-φ (lsyGOEClassicalLocation j))))| ≤
      Arow*M^(-cRow) at hRawE
    unfold φ at hRawE
    rw [hLab] at hRawE
    exact hRawE
  have hR₁ : M*(ρ₀:ℝ)*M^(-1-cPar) = (ρ₀:ℝ)*M^(-cPar) := by
    rw [mul_comm M (ρ₀:ℝ),mul_assoc]
    nth_rw 1 [← Real.rpow_one M]
    rw [← Real.rpow_add hM,show 1+(-1-cPar) = -cPar by ring]
  have hBoth : |M*(ρ₀:ℝ)*((z₁-Γ₁)-(z₀-Γ₀))-(ζZ w-ζY w)| ≤ A*M^(-γ) := by
    have hExp : M*(ρ₀:ℝ)*((z₁-Γ₁)-(z₀-Γ₀))-(ζZ w-ζY w) =
        M*(ρ₀:ℝ)*((z₁-Γ₁)-(z₀-Γ₀)-row)+(M*(ρ₀:ℝ)*row-(ζZ w-ζY w)) := by ring
    rw [hExp]
    have hScaled : |M*(ρ₀:ℝ)*((z₁-Γ₁)-(z₀-Γ₀)-row)| ≤ (ρ₀:ℝ)*M^(-cPar) := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ M*(ρ₀:ℝ)),← hR₁]
      exact mul_le_mul_of_nonneg_left hAlphaE (by positivity)
    refine ((abs_add_le _ _).trans (add_le_add hScaled hRowE)).trans ?_
    change (ρ₀:ℝ)*M^(-cPar)+Arow*M^(-cRow) ≤ ((ρ₀:ℝ)+Arow)*M^(-γ)
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM₁ (neg_le_neg (min_le_left _ _))) (by positivity))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM₁ (neg_le_neg (min_le_right _ _))) hArow.le)
  have hCentre : |Γ₁-Γ₀| ≤ 2*Cpar*M^(e+ω₁-1-ω₀/2) :=
    (abs_sub _ _).trans ((add_le_add (hCE true) (hCE false)).trans_eq (by ring))
  have hError := abs_dysonPadded_unfolded_sub_shift_le (show 0 ≤ (ρ₀:ℝ) by positivity) (hSE false) (hSE true) hCentre hBoth
  constructor
  · have hE := hError.trans (by
      change A*M^(-γ)+M*(ρ₀:ℝ)*(N^(-100:ℝ)+N^(-100:ℝ)+2*Cpar*M^(e+ω₁-1-ω₀/2)) ≤ N^(-d)
      rw [show N^(-100:ℝ)+N^(-100:ℝ) = 2*N^(-100:ℝ) by ring]
      exact hPower)
    change |N*(ρ₀:ℝ)*Z w j-(N*(ρ₀:ℝ)*Y w j+(ζZ w-ζY w))| ≤ _
    rwa [show N*(ρ₀:ℝ)*Z w j-(N*(ρ₀:ℝ)*Y w j+(ζZ w-ζY w)) =
      N*(ρ₀:ℝ)*(Z w j-Y w j)-(ζZ w-ζY w) by ring]
  · obtain ⟨hRig,hGrid⟩ := (hData w hBaseMem true).2.2.2.2 t i hIobs
    have hGrid' : |M*(ρ₀:ℝ)*(Γ (w.1,1) i t-Γ₁)-((i:ℝ)-(origin:ℝ))| ≤ (ρ₀:ℝ)*Cpar := by
      rw [hρc]
      have hρp : 0 < semicircleDensity 0 := by rw [← hρc]; exact hρ₀
      let v := Γ (w.1,1) i t-Γ (w.1,1) origin t-(((i:ℝ)-(origin:ℝ))/M)/semicircleDensity 0
      change |v| ≤ Cpar/M at hGrid
      have h : |(M*semicircleDensity 0)*v| ≤ (M*semicircleDensity 0)*(Cpar/M) := by
        rw [abs_mul,abs_of_nonneg (show 0 ≤ M*semicircleDensity 0 by positivity)]
        exact mul_le_mul_of_nonneg_left hGrid (by positivity)
      have hFormula : (M*semicircleDensity 0)*(Γ (w.1,1) i t-Γ (w.1,1) origin t-
          (((i:ℝ)-(origin:ℝ))/M)/semicircleDensity 0) =
          M*semicircleDensity 0*(Γ (w.1,1) i t-Γ₁)-((i:ℝ)-(origin:ℝ)) := by
        unfold Γ₁
        field_simp [hM.ne',hρp.ne'] <;> ring
      unfold v at h
      rw [hFormula] at h
      exact h.trans_eq (by field_simp [hM.ne'] <;> ring)
    have hAmp := abs_dysonPadded_unfolded_le_of_rigidity (show 0 < (ρ₀:ℝ) from hρ₀) (hSE true) hRig (hCE true) hGrid'
    have hGpow : M*N^(-100:ℝ) ≤ 1 := by
      have hM₂ : M ≤ N^2 := by unfold N M; push_cast; nlinarith only [sq_nonneg (n:ℝ)]
      have hP : M ≤ N^(100:ℝ) := hM₂.trans (by rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num))
      rw [Real.rpow_neg hN.le,← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hN _)]
      exact hP
    have hMul (v : ℝ) : M*M^v = M^(1+v) := by nth_rw 1 [← Real.rpow_one M]; exact (Real.rpow_add hM 1 v).symm
    have hCpow : M*M^(e+ω₁-1-ω₀/2) ≤ 1 := by
      rw [hMul]
      exact Real.rpow_le_one_of_one_le_of_nonpos hM₁ (by dsimp [e]; linarith only [hSep])
    have hRigpow : M*M^(ξ-1) ≤ M^εobs := by
      rw [hMul,show 1+(ξ-1) = ξ by ring]
      exact Real.rpow_le_rpow_of_exponent_le hM₁ hξobs
    have hExpo : εobs ≤ 1 := by linarith only [hεobs₁,hω₁]
    have hTmp : M^εobs ≤ 2*N^εobs := by
      have h := Real.rpow_le_rpow hM.le hMN hεobs.le
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hN.le] at h
      have hTwo : (2:ℝ)^εobs ≤ 2 := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hExpo)
      exact h.trans (mul_le_mul_of_nonneg_right hTwo (by positivity))
    refine hAmp.trans ?_
    calc
      _ = |(i:ℝ)-(origin:ℝ)|+(ρ₀:ℝ)*Cpar+(ρ₀:ℝ)*(M*N^(-100:ℝ))+(ρ₀:ℝ)*(M*M^(ξ-1))+
          ((ρ₀:ℝ)*Cpar)*(M*M^(e+ω₁-1-ω₀/2)) := by ring
      _ ≤ (1+2*(ρ₀:ℝ)*(Cpar+1))*M^εobs := by
        have hOne : 1 ≤ M^εobs := Real.one_le_rpow hM₁ hεobs.le
        have hρ := show 0 ≤ (ρ₀:ℝ) by positivity
        have hCρ := mul_nonneg hρ hCpar
        nlinarith only [hJ,mul_le_mul_of_nonneg_left (hGpow.trans hOne) hρ,
          mul_le_mul_of_nonneg_left hRigpow hρ,mul_le_mul_of_nonneg_left (hCpow.trans hOne) hCρ,
          mul_le_mul_of_nonneg_left hOne hCρ]
      _ ≤ Camp*N^εobs := by
        exact (mul_le_mul_of_nonneg_left hTmp (by positivity)).trans_eq (by unfold Camp; ring)

end LevyProbe
