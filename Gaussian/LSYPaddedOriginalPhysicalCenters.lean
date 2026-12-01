module

public import Gaussian.LSYPaddedObservedCenterComparison
public import Gaussian.LSYPaddedCenterErrorPowers
public import Gaussian.DysonPaddedNativeEndpointTrace
public import Gaussian.DysonPaddedPublishedTraceTransfer
public import Gaussian.LSYNativeCenterDynamics
public import Gaussian.DiagonalUpperOperatorNorm

/-! Appendix A.9 on the same original native and padded comparison carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped NNReal unitInterval

namespace LevyProbe

set_option maxHeartbeats 1200000 in
/-- The two physical center errors are smaller than one native microscopic
spacing. The trace, center, and native spectra all come from the selected
joint comparison, with the native marginal laws of LSY v4. -/
theorem exists_eventually_lsy_padded_originalPhysicalCenters
    {δ A sigma τ τ₀ D ω₀ ω₁ r Bpole Btrace : ℝ}
    (hδ : 0 < δ) (hA : 1 < A) (hσ : 0 < sigma) (hτ : 0 < τ) (hτ₀ : 0 < τ₀) (hD : 0 ≤ D)
    (hω₁ : 0 < ω₁) (hω₁₁ : ω₁ < 1) (hGap : ω₁+sigma < ω₀/2)
    (hr : 0 < r) (hBpole : 0 ≤ Bpole) (hBtrace : 0 ≤ Btrace) :
    let Cghost := max (A+3) 5
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g : ℝ) (t₀ : ℝ≥0),
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let P := (gaussianFrom u (t₀:ℝ)).prod (goe (n+1))
      let Ω := (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n
      0 < G → G ≤ 1 → N^(δ-1) ≤ g → RegularAt u 0 G g 10 A → N^δ*g ≤ (t₀:ℝ) →
      (t₀:ℝ) ≤ N^(-δ)*G^2 → (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      τ₀*N^(ω₀-1) ≤ (t₀:ℝ) →
      ∀ (ix iy : Fin (n+1)), freeClassicalLocation u (t₀:ℝ) ix = 0 →
      let center : Bool → Fin (n+1) := fun b => if b then ix else iy
      ∀ {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q],
      ∀ R : DysonPaddedPairWindow P Q 1 center (2*N^(Cghost+200)) (N^5) dysonPaddedMatrixStarts,
      ∀ (h : ℝ≥0), 0 < h → (h:ℝ) ≤ N^(-τ)*(t₀:ℝ) → κ*(h:ℝ) ≤ 9*M^(ω₁-1) →
        let U := κ*(h:ℝ)
        let hU : 0 ≤ U := mul_nonneg (dysonPaddedEnergyScale_pos n).le h.coe_nonneg
        let J := Icc (0:ℝ) U
        ∀ (q : ℝ) (μ : Ω × I → Measure ℝ) (good : Set Ω) (Z : Ω × I → DysonWindowPath (2*n+1) U)
          (Γ rate : Ω × I → C(J,ℝ)),
        (∀ (w : Ω) (a : I) (t : J), Z (w,a) t = R.normalizedTraceTrack (fun _ => 0) w a.val t.val) →
        (∀ w ∈ good, ∀ a : I, LSYPaddedObservedCenter (μ (w,a)) hU q (Γ (w,a)) (rate (w,a))) →
        (∀ w ∈ good, ∀ a : I, LSYPaddedObservedCenterLocalLaw (μ (w,a)) (Γ (w,a)) (rate (w,a)) (Z (w,a))
          (r*(κ*G)) (κ*G/4) (κ*(t₀:ℝ)) Bpole Btrace sigma) →
        (P.prod Q).real {w | w ∈ good ∧ ∃ (b : Bool) (s : Icc (0:ℝ) (h:ℝ)),
          N^(-1-c) < |lsyPaddedCenterPhysical κ h hU (Γ (w,dysonPaddedEndpointLabel b)) s.val-
            (if b then freeClassicalLocation u ((t₀:ℝ)+s.val) ix else 0)|} ≤ N^(-D) := by
  intro Cghost
  let β := min (δ/8) (1/16:ℝ)
  let D₀ := D+3
  have hβ : 0 < β := lt_min (by positivity) (by norm_num)
  have hβδ : 4*β ≤ δ := by have h := min_le_left (δ/8) (1/16:ℝ); dsimp only [β]; linarith only [h,hδ]
  have hβ₄ : β < 1/4 := (min_le_right _ _).trans_lt (by norm_num)
  have hσgap : sigma < ω₀/2 := (lt_add_of_pos_left _ hω₁).trans hGap
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; linarith only [hD]
  obtain ⟨Kn,hKn,hNativeTrace⟩ := exists_eventually_measureReal_dysonPadded_nativeEndpoint_trace
    hδ hβ hβδ hβ₄ hA hσ hD₀
  obtain ⟨K₂,hK₂,hNativeDynamics⟩ := exists_eventually_lsy_nativeCenter_dynamics hδ hβ hβδ hA
  let coTrace := Btrace*(2:ℝ)^sigma+1+max 3 Kn
  let coDer := max (2*Bpole) K₂
  have hCoTrace : 0 ≤ coTrace := by dsimp only [coTrace]; positivity
  have hCoDer : 0 ≤ coDer := hK₂.le.trans (le_max_right _ _)
  let budget := 4*(coTrace+coDer)
  have hBudget : 0 ≤ budget := by dsimp only [budget]; positivity
  obtain ⟨c,hc,hPower⟩ := exists_eventually_lsy_padded_center_error_power (τ:=τ₀) (K:=18)
    hσ.le hτ₀ hBudget (by norm_num) hGap
  let hSucc := tendsto_add_atTop_nat 1
  let hNtop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hSucc
  have hSmall := (((tendsto_rpow_neg_atTop hτ).comp hNtop).const_mul (max 1 coDer)).eventually_le_const
    (show max 1 coDer*0 < (1/2:ℝ) by simp)
  refine ⟨c,hc,?_⟩
  filter_upwards [hNativeTrace,hSucc.eventually hNativeDynamics,hSmall,hPower,
    eventually_measureReal_dysonPaddedPairWindow_normalized_trace_bad_le A D₀,
    eventually_lsy_padded_center_height_lower hσ.le hτ₀ hσgap,
    hSucc.eventually (eventually_lsy_nativeEndpoint_trace_scale hδ hβ hβδ
      (show 0 < 1/(16*A^2) by positivity)),eventually_ge_atTop (2:ℕ)]
    with n hNativeTrace hDynamics hSmall hPower hGhostTrace hHeight hVariance hn
  intro u G g t₀ N M κ P Ω hG hG₁ hg hRegular ht₀₁ ht₀₂ hDiag hBase ix iy hStart
    center Q _ R h hh hShort hNom U hU J q μ good Z Γ rate hTrack hC hLocal
  let S := Icc (0:ℝ) (h:ℝ)
  let QP := P.prod Q
  let hOne : (0:ℝ) ≤ 1 := zero_le_one
  let η := Real.sqrt ((t₀:ℝ)/N)
  let IHeight := Icc (N^(4*β-1)) (1/(16*A^2))
  let x (b : Bool) (w : Ω) := extendDysonWindowPath hOne (R.nativePath b w)
  let z (E : ℝ) := (E:ℂ)+(η:ℂ)*Complex.I
  let f (w : Ω) (b : Bool) := lsyPaddedCenterPhysical κ h hU (Γ (w,dysonPaddedEndpointLabel b))
  let g₁ (s : ℝ) := freeClassicalLocation u ((t₀:ℝ)+s) ix
  let m (s E : ℝ) := finiteFreeRealStieltjes (eigenvalue u) ((t₀:ℝ)+s) E
  let mη (s E : ℝ) := freeStieltjes u ((t₀:ℝ)+s) E η
  let B := coTrace*N^sigma/N
  let K := coDer/(t₀:ℝ)
  have hκ := dysonPaddedEnergyScale_pos n
  obtain ⟨hκhalf,hκ₁⟩ := dysonPaddedEnergyScale_bounds n
  have hN₂ : 2 ≤ N := by dsimp only [N]; exact_mod_cast (by omega : 2 ≤ n+1)
  have hN₁ : 1 ≤ N := (by norm_num : (1:ℝ) ≤ 2).trans hN₂
  have hN := zero_lt_one.trans_le hN₁
  have hM : 0 < M := Nat.cast_pos.mpr (Nat.succ_pos (2*n))
  have hNM : N ≤ M := by dsimp only [N,M]; exact_mod_cast (by omega : n+1 ≤ 2*n+1)
  have hM₂ : M ≤ 2*N := by dsimp only [M,N]; push_cast; linarith
  have ht₀ : 0 < (t₀:ℝ) := (mul_pos hτ₀ (Real.rpow_pos_of_pos hN _)).trans_le hBase
  have ht₀₁' : (t₀:ℝ) ≤ 1 := ht₀₂.trans
    ((mul_le_of_le_one_left (sq_nonneg G) (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.2 hδ.le))).trans
      (pow_le_one₀ hG.le hG₁))
  have hT₀ : (h:ℝ) ≤ (t₀:ℝ) := hShort.trans
    (mul_le_of_le_one_left ht₀.le (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.2 hτ.le)))
  have hSmall' : max 1 coDer*N^(-τ) ≤ (1/2:ℝ) := by
    change max 1 coDer*(((n+1:ℕ):ℝ)^(-τ)) ≤ (1/2:ℝ) at hSmall
    exact hSmall
  have hHalf : (h:ℝ) ≤ 1/2 := hShort.trans
    ((mul_le_of_le_one_right (Real.rpow_nonneg hN.le _) ht₀₁').trans
      ((le_mul_of_one_le_left (Real.rpow_nonneg hN.le _) (le_max_left (1:ℝ) coDer)).trans hSmall'))
  have hH₁ : (h:ℝ) ≤ 1 := hHalf.trans (by norm_num)
  have hK : 0 ≤ K := div_nonneg hCoDer ht₀.le
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hKsmall : K*(h:ℝ) ≤ 1/2 := by
    have hs := mul_le_mul_of_nonneg_left hShort hK
    have he : K*(N^(-τ)*(t₀:ℝ)) = coDer*N^(-τ) := by dsimp only [K]; field_simp [ht₀.ne']
    rw [he] at hs
    exact hs.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN.le _)).trans hSmall')
  have hPaddedScale : (h:ℝ) ≤ 18*N^(ω₁-1) := by
    have hOneSide := hNom.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hN hNM (by linarith only [hω₁₁])) (by norm_num))
    linarith only [hOneSide,mul_le_mul_of_nonneg_right hκhalf h.coe_nonneg]
  obtain ⟨_,_,_,hηScale,_⟩ := hVariance G g (t₀:ℝ) (h:ℝ) hG hG₁ hg ht₀₁ ht₀₂ hT₀
  have hη : 0 < η := Real.sqrt_pos.2 (div_pos ht₀ hN)
  have hηFloor : N⁻¹ ≤ η := by
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hβ])).trans hηScale.1
  have hη₁ : η ≤ 1 := by
    have hA₁ : 1 ≤ A^2 := one_le_pow₀ hA.le
    exact hηScale.2.trans ((div_le_one (by positivity : 0 < 16*A^2)).2 (by linarith only [hA₁]))
  have hHeightPad : κ*η ∈ Icc (M^(sigma-1)) 1 :=
    ⟨hHeight (t₀:ℝ) hBase,(mul_le_of_le_one_left hη.le hκ₁).trans hη₁⟩
  obtain ⟨hg₀,hgC,hgLoc,hgD,hmHeight,hmMove⟩ := hDynamics u G g (t₀:ℝ) (h:ℝ) ix
    hG hG₁ hg hRegular ht₀₁ ht₀₂ hDiag hStart h.coe_nonneg hT₀
  have hNorm : ‖u‖ ≤ N^A := by
    rw [norm_upperEntries_eq_euclidean_of_diagonal u hDiag]
    exact hRegular.2.1
  have hNativeTrace := hNativeTrace u G g t₀ R h h.coe_nonneg hHalf hT₀ hG hG₁ hg hRegular ht₀₁ ht₀₂ hDiag
  have hGhostTrace := hGhostTrace u (t₀:ℝ) ht₀₁' center R hNorm
  let fail₁ : Set Ω := {w | ∃ s ∈ S, ∃ E ∈ Icc (-(G/2)) (G/2), ∃ v ∈ IHeight,
    let zz := (E:ℂ)+(v:ℂ)*Complex.I
    Kn*N^sigma/(N*v) < |(stieltjesVector (x true w s) zz).re-(freeStieltjes u ((t₀:ℝ)+s) E v).re|}
  let fail₀ : Set Ω := {w | ∃ s ∈ S, ∃ v ≥ N⁻¹,
    3*N^sigma/(N*v) < |(stieltjesVector (x false w s) ⟨0,v⟩).re|}
  let failPad : Set Ω := {w | ∃ (b : Bool) (s : Icc (0:ℝ) 1) (v : ℂ), |v.re| ≤ 1 ∧ N⁻¹ ≤ v.im ∧
    2*N^(-98:ℝ) < ‖stieltjesVector (R.normalizedPath 0 (dysonPaddedEndpointLabel b) w
      (DysonPaddedPairWindow.normalizedTime n s)) ((κ:ℂ)*v)-stieltjesVector (R.nativePath b w s) v‖}
  have hFail : QP.real (fail₁ ∪ (fail₀ ∪ failPad)) ≤ N^(-D) := by
    have h₁ : QP.real fail₁ ≤ N^(-D₀) := hNativeTrace.1
    have h₀ : QP.real fail₀ ≤ N^(-D₀) := hNativeTrace.2
    have hPad : QP.real failPad ≤ N^(-D₀) := hGhostTrace
    refine ((measureReal_union_le _ _).trans (add_le_add h₁ ((measureReal_union_le _ _).trans
      (add_le_add h₀ hPad)))).trans ?_
    have h3 : 3 ≤ N^3 := (by norm_num : (3:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hN₂ 3)
    dsimp only [D₀]
    rw [show -(D+3) = -D-3 by ring,Real.rpow_sub hN,show N^(3:ℝ)=N^3 by norm_num,
      ← add_div,← add_div,div_le_iff₀ (by positivity : 0 < N^3)]
    nlinarith only [mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hN.le (-D))]
  refine (measureReal_mono ?_).trans hFail
  rintro w ⟨hw,b,s,hBad⟩
  by_contra hNone
  have hF₁ : w ∉ fail₁ := fun h => hNone (Or.inl h)
  have hF₀ : w ∉ fail₀ := fun h => hNone (Or.inr (Or.inl h))
  have hFP : w ∉ failPad := fun h => hNone (Or.inr (Or.inr h))
  let a (b : Bool) := dysonPaddedEndpointLabel b
  let v (u : S) : J := ⟨κ*u.val,mul_nonneg hκ.le u.property.1,mul_le_mul_of_nonneg_left u.property.2 hκ.le⟩
  let sUnit (u : S) : Icc (0:ℝ) 1 := ⟨u.val,u.property.1,u.property.2.trans hH₁⟩
  have hLoc (b : Bool) (u : S) : f w b u.val ∈ Icc (-(G/2)) (G/2) := by
    have hv := (hLocal w hw (a b)).position (v u)
    have hRcap := (hLocal w hw (a b)).radius_le
    have he : κ*f w b u.val = Γ (w,a b) (v u) := by
      dsimp only [f,lsyPaddedCenterPhysical]
      rw [projIcc_of_mem hU (v u).property,← mul_div_assoc]
      exact mul_div_cancel_left₀ _ hκ.ne'
    have hκLoc : κ*f w b u.val ∈ Icc (-(κ*G/2)) (κ*G/2) := by
      rw [he]
      exact ⟨by linarith only [hv.1,hRcap,mul_nonneg hκ.le hG.le],
        by linarith only [hv.2,hRcap,mul_nonneg hκ.le hG.le]⟩
    exact ⟨(le_of_mul_le_mul_left (by linarith only [hκLoc.1] : κ*(-(G/2)) ≤ κ*f w b u.val) hκ),
      (le_of_mul_le_mul_left (by linarith only [hκLoc.2] : κ*f w b u.val ≤ κ*(G/2)) hκ)⟩
  have hZnRe (E : ℝ) : (z E).re = E := by simp [z,Complex.mul_re]
  have hZnIm (E : ℝ) : (z E).im = η := by simp [z,Complex.mul_im]
  have hZscale (E : ℝ) : (κ:ℂ)*z E = ((κ*E:ℝ):ℂ)+((κ*η:ℝ):ℂ)*Complex.I := by
    unfold z
    rw [mul_add,← mul_assoc,← Complex.ofReal_mul,← Complex.ofReal_mul]
  have hBound (u : S) (b : Bool) (E : ℝ) (hE : |E| ≤ 1)
      (hLocalE : κ*E ∈ Icc (-(2*(r*(κ*G)))) (2*(r*(κ*G)))) :
      ‖freeSpectralMeasureStieltjes (μ (w,a b)) (κ*u.val) ((κ:ℂ)*z E)-
        stieltjesVector (x b w u.val) (z E)‖ ≤ (Btrace*(2:ℝ)^sigma+1)*N^sigma/(N*η) := by
    have hS := hTrack w (a b) (v u)
    have hτ : Z (w,a b) (v u) = R.normalizedPath 0 (a b) w (DysonPaddedPairWindow.normalizedTime n (sUnit u)) :=
      hS.trans (R.normalizedTraceTrack_at_physicalTime w (a b) (sUnit u))
    have hX : x b w u.val = R.nativePath b w (sUnit u) := extendDysonWindowPath_of_mem hOne _ (sUnit u).property
    have hPadCmp : ‖stieltjesVector (Z (w,a b) (v u)) ((κ:ℂ)*z E)-stieltjesVector (x b w u.val) (z E)‖ ≤
        2*N^(-98:ℝ) := by
      rw [hτ,hX]
      exact le_of_not_gt (fun hh => hFP ⟨b,sUnit u,z E,by simpa only [hZnRe] using hE,
        by simpa only [hZnIm] using hηFloor,hh⟩)
    have hTrace := (hLocal w hw (a b)).trace (v u) (κ*E) hLocalE (κ*η) hHeightPad
    rw [← hZscale] at hTrace
    have hPow : M^sigma ≤ (2:ℝ)^sigma*N^sigma := (Real.rpow_le_rpow hM.le hM₂ hσ.le).trans_eq
      (Real.mul_rpow (by norm_num) hN.le)
    have hKN : M*κ = N := mul_dysonPaddedEnergyScale n
    have hBtrace' : Btrace*M^sigma/(M*(κ*η)) ≤ Btrace*(2:ℝ)^sigma*N^sigma/(N*η) := by
      rw [← mul_assoc,hKN, mul_assoc Btrace]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hBtrace) (by positivity)
    have hGhostSmall : 2*N^(-98:ℝ) ≤ N^sigma/(N*η) := by
      have h1 : 2*N^(-98:ℝ) ≤ N⁻¹ := calc
        _ ≤ N*N^(-98:ℝ) := mul_le_mul_of_nonneg_right hN₂ (Real.rpow_nonneg hN.le _)
        _ = N^(-97:ℝ) := by nth_rw 1 [← Real.rpow_one N]; rw [← Real.rpow_add hN]; norm_num
        _ ≤ _ := by rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)
      refine h1.trans ((le_div_iff₀ (mul_pos hN hη)).mpr ?_)
      rw [← mul_assoc,inv_mul_cancel₀ hN.ne',one_mul]
      exact hη₁.trans (Real.one_le_rpow hN₁ hσ.le)
    have hTraceMix := (norm_sub_rev _ _).trans_le (hTrace.trans hBtrace')
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add hTraceMix (hPadCmp.trans hGhostSmall)).trans_eq (by ring))
  have hKin : 2*(Bpole/(t₀:ℝ)) ≤ K := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_max_left _ _) ht₀.le
  have hKout : K₂/(t₀:ℝ) ≤ K := div_le_div_of_nonneg_right (le_max_right _ _) ht₀.le
  have hNormNative (u : ℝ) (hu : u ∈ Ioo (0:ℝ) (h:ℝ)) :
      ‖mη u (f w true u)-m u (f w true u)‖ ≤ K*η ∧
      ‖m u (f w true u)-m u (g₁ u)‖ ≤ K*|f w true u-g₁ u| := by
    let su : S := ⟨u,Ioo_subset_Icc_self hu⟩
    exact ⟨(hmHeight u su.property _ (hLoc true su) η ⟨hη,hηScale.2⟩).trans
      (mul_le_mul_of_nonneg_right hKout hη.le),
      (hmMove u su.property _ (Ioo_subset_Icc_self (hgLoc u su.property)) _ (hLoc true su)).trans
        (mul_le_mul_of_nonneg_right hKout (abs_nonneg _))⟩
  have hCmp := abs_lsyPaddedObservedCenterPhysical_sub_le hκ h.coe_nonneg ht₀
    (mul_pos hr (mul_pos hκ hG)) hBpole (fun b => μ (w,a b)) (fun b => Γ (w,a b))
    (fun b => rate (w,a b)) (fun b => Z (w,a b)) q (fun b => hC w hw (a b))
    (fun b => hLocal w hw (a b)) hB hK hη hKsmall hKin hg₀ hgC m mη
    (fun u => stieltjesVector (x false w u) (z 0)) (fun u => stieltjesVector (x true w u) (z (f w true u)))
    hgD hNormNative (by
      intro u hu
      let su : S := ⟨u,Ioo_subset_Icc_self hu⟩
      have hr₀ : 0 ≤ r*(κ*G) := by positivity
      have hLoc₁ : κ*f w true u ∈ Icc (-(2*(r*(κ*G)))) (2*(r*(κ*G))) := by
        have hThis := (hLocal w hw (a true)).position (v su)
        have hEq : κ*f w true u = Γ (w,a true) (v su) := by
          dsimp only [f,lsyPaddedCenterPhysical]
          rw [projIcc_of_mem hU (v su).property,← mul_div_assoc]
          exact mul_div_cancel_left₀ _ hκ.ne'
        rw [hEq]
        exact ⟨by linarith only [hThis.1,hr₀],by linarith only [hThis.2,hr₀]⟩
      have hE₁ : |f w true u| ≤ 1 := ((abs_le.2 (hLoc true su)).trans (by linarith only [hG₁]))
      have hF₀' : |(stieltjesVector (x false w u) (z 0)).re| ≤ 3*N^sigma/(N*η) := by
        have he : z 0 = ⟨0,η⟩ := by apply Complex.ext <;> simp [hZnRe,hZnIm]
        rw [he]
        exact le_of_not_gt fun h => hF₀ ⟨u,su.property,η,hηFloor,h⟩
      have hF₁' : |(stieltjesVector (x true w u) (z (f w true u))).re-(mη u (f w true u)).re| ≤
          Kn*N^sigma/(N*η) := le_of_not_gt fun h => hF₁ ⟨u,su.property,_,hLoc true su,η,hηScale,h⟩
      have hAbsBound (C : ℝ) (hC : C ≤ coTrace) : C*N^sigma/(N*η) ≤ B/η := by
        dsimp only [B]
        rw [div_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hN.le _)) (by positivity)
      have hCo : Btrace*(2:ℝ)^sigma+1 ≤ coTrace := le_add_of_nonneg_right
        ((by norm_num : (0:ℝ)≤3).trans (le_max_left _ _))
      have hPos : 0 ≤ Btrace*(2:ℝ)^sigma+1 := by positivity
      refine ⟨(hBound su false 0 (by simp) (by simp only [mul_zero]; constructor <;> linarith only [hr₀])).trans
          (hAbsBound _ hCo), hF₀'.trans (hAbsBound _ ?_), ?_, hF₁'.trans (hAbsBound _ ?_)⟩
      · exact (le_max_left (3:ℝ) Kn).trans (le_add_of_nonneg_left hPos)
      · rw [abs_sub_comm,← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans ((hBound su true _ hE₁ hLoc₁).trans (hAbsBound _ hCo))
      · exact (le_max_right (3:ℝ) Kn).trans (le_add_of_nonneg_left hPos))
  have hBalance := interpolationCenter_cutoff_balance (W:=coTrace) hN₁ ht₀ hCoDer hσ.le
  have hDecay : 4*(h:ℝ)*(B/η+K*η) ≤ N^(-1-c) := by
    refine ((mul_le_mul_of_nonneg_left hBalance (by positivity : 0 ≤ 4*(h:ℝ))).trans_eq ?_).trans
      (hPower (t₀:ℝ) h hBase hPaddedScale)
    dsimp only [budget]
    ring
  cases b
  · exact (not_lt_of_ge (((hCmp s.val s.property).1).trans hDecay)) (by simpa only [Bool.false_eq_true,ite_false,sub_zero] using hBad)
  · exact (not_lt_of_ge (((hCmp s.val s.property).2).trans hDecay)) (by simpa only [ite_true] using hBad)

end LevyProbe
