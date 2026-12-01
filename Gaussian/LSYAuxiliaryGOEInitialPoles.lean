module

public import Gaussian.LSYAuxiliaryGOEInitialData
public import Gaussian.LSYAuxiliaryGOEPaddedChart
public import Gaussian.DysonPaddedMixedNativeConditionalTrace
public import Gaussian.DysonPaddedPolynomialStart
public import Gaussian.DysonPaddedTraceBudgets
public import Gaussian.ShortRangeDuhamelPowerScales

/-! The auxiliary GOE pair satisfies the same normalized conditional local law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

set_option maxHeartbeats 1000000 in
/-- The actual two GOE starts have one Borel frame with the shared exact
semicircle chart, actual initial poles, and conditional Gaussian trace
estimates for every interpolation label and every closed variance time. -/
theorem exists_eventually_lsy_auxiliaryGOE_initialPoles
    {δ σ τ q D : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hσ₁ : σ < 1/4)
    (hτ : 0 < τ) (hq : 0 < q) (hq₁ : q < 1) (hD : 0 ≤ D) (kHeight : ℕ) :
    let c := 1/(2*Real.pi)
    let C := 1/Real.pi
    let a := c/(32*C)
    let l := 1/C
    let L := 1/c
    let B₁ := 1/c^3
    let B₂ := (3+C)/c^5
    let β := σ/2
    let d := min (1/4 : ℝ) ((1-q)*a/4)
    ∃ W U B V : ℝ, 0 < W ∧ 0 < U ∧ 0 < B ∧ 0 < V ∧
    ∀ᶠ n : ℕ in atTop, ∀ G g t₀ : ℝ,
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let i₀ : Fin (n+1) := ⟨n/2,by omega⟩
      let p := if Even (n+1) then (1:ℝ) else 1/2
      let P := (goe (n+1)).prod (goe (n+1))
      let outer := 2*N^(205:ℝ)
      let gap := N^5
      let Iη := Icc (M^(σ-1)) (M^kHeight)
      0 < G → G ≤ N^(-δ) → N^(δ-1) ≤ g → N^δ*g ≤ t₀ → t₀ ≤ N^(-δ)*G^2 →
      (88*Real.pi)*N^(β-1) ≤ G →
      ∃ k : ℕ, ∃ lo hi : Fin (n+1), ∃ f : ℝ → ℝ,
      ∃ good : Set (UpperEntries (n+1) × UpperEntries (n+1)),
        let lo' := dysonPaddedRank i₀ lo
        let hi' := dysonPaddedRank i₀ hi
        let mid := dysonPaddedMiddle n
        let F := dysonPaddedLabel i₀ f
        let x b w := dysonPaddedMatrixStarts b w
        let X b w := dysonPaddedCenteredInput i₀ (dysonPaddedAdaptiveOuter outer (x b w)) gap 0 (x b w)
        let v α w := affineSpectralPosition (X false w) (fun j => X true w j-X false w j) α
        let μ w α := interpolationReferenceMeasure p lo' hi' F (v α w)
        lo' < mid ∧ mid < hi' ∧ (lo':ℝ) = (mid:ℝ)-(k:ℝ) ∧ (hi':ℝ) = (mid:ℝ)+(k:ℝ) ∧
        c*N*G/32 ≤ (k:ℝ) ∧ (k:ℝ) ≤ c*N*G/16 ∧ Continuous f ∧
        (∀ y ∈ Icc (lo:ℝ) (hi:ℝ), |f y| ≤ G/16 ∧ semicircleCumulativeMass (f y) = (y+p)/N) ∧
        F (lo':ℝ) ≤ -(a*(κ*G)) ∧ a*(κ*G) ≤ F (hi':ℝ) ∧
        LSYMixedInterpolationChartData lo' hi' mid (fun _ => F) (κ*t₀) l L B₁ B₂ (semicircleDensity 0) ∧
        MeasurableSet good ∧ P.real goodᶜ ≤ M^(-D) ∧
        ∀ w ∈ good,
          (∀ b, StrictMono (x b w) ∧ (∀ i, |x b w i| ≤ N^2+1) ∧ ∀ i, |X b w i| ≤ 4*M^(205:ℝ)) ∧
          (∀ i, |X true w i-X false w i| ≤ 8*M^(205:ℝ)) ∧
          ∀ α ∈ Icc (0:ℝ) 1,
            Monotone (v α w) ∧ (∀ i ∈ Icc lo' hi', |v α w i-F i| ≤ M^(β-1)) ∧
            (∀ E ∈ Icc (q*F lo') (q*F hi'), ∀ z : ℂ, 0 < z.im → |z.re-E| ≤ Real.sqrt (κ*t₀) →
              (spectralMeasureStieltjes (μ w α) z).im ≤ U ∧
              ‖∫ x, (spectralCauchyKernel z x)^2 ∂(μ w α)‖ ≤ B/(κ*t₀) ∧
              (∀ u ∈ Ioc (0:ℝ) (d*(κ*G)), (2/L)*u ≤ (μ w α).real (Icc (z.re-u) (z.re+u))) ∧
              (z.im ≤ 11 → V ≤ (spectralMeasureStieltjes (μ w α) z).im)) ∧
            ∀ s : ℝ, 0 ≤ s → s ≤ N^(-τ)*t₀ →
              (gaussianFrom (diagonalEntries (v α w)) (κ*s)).real {A |
                ∃ E ∈ Icc (q*F lo') (q*F hi'), ∃ η ∈ Iη,
                W*M^σ/(M*η) < ‖traceResolvent A E η-
                  freeSpectralMeasureStieltjes (μ w α) (κ*s) ((E:ℂ)+(η:ℂ)*Complex.I)‖} ≤ M^(-D) := by
  intro c C a l L B₁ B₂ β d
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 < C := by unfold C; positivity
  have ha : 0 < a := by unfold a; positivity
  have hl : 0 < l := by unfold l; positivity
  have hL : 0 < L := by unfold L; positivity
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hβ : 0 < β := half_pos hσ
  have hβσ : β < σ := half_lt_self hσ
  have hβ₁ : β < 1/2 := hβσ.trans (hσ₁.trans (by norm_num))
  obtain ⟨Cenv,hCenv,hGOE⟩ := exists_eventually_lsy_auxiliaryGOE_initialPairData hβ
    (hβ₁.trans (by norm_num)) (D:=D+1)
  let lower := 1/(44*Real.pi)
  have hLower : 0 < lower := by unfold lower; positivity
  obtain ⟨W,hW,hLaw⟩ := exists_eventually_gaussianFrom_lsyPaddedMixed_closedTimeLaw
    (β:=β) (θ:=σ) (ε:=σ) (q:=q) (l:=l) (L:=L) (B₁:=B₁) (B₂:=B₂)
    (Ux:=3) (Uy:=3) (c:=lower) (C:=Cenv)
    hδ hβ.le hβ₁ hβσ hβσ (hσ₁.trans (by norm_num)) hτ hD hq hq₁ ha hl hL
    (by norm_num) (by norm_num) hLower hCenv.le kHeight
  obtain ⟨U,B,V,hU,hB,hV,hPole⟩ := exists_eventually_dysonPaddedMixed_referencePoles
    (B₁:=B₁) (B₂:=B₂) (Ux:=4) (Uy:=4) (c:=lower) (C:=Cenv)
    hδ hβ.le hq hq₁ ha hl hL (by norm_num) (by norm_num) hLower hCenv.le
  refine ⟨W,U,B,V,hW,hU,hB,hV,?_⟩
  have hNat : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [hGOE,hLaw,hPole,eventually_lsy_auxiliaryGOE_paddedChart,
    eventually_dysonPadded_probability_budget hD,
    eventually_abs_dysonPaddedCenteredStart_le (A:=2) (C:=5) (by norm_num) (by norm_num) (by norm_num) hCenv.le,
    hNat.eventually (eventually_shortRangeConstant_le_nat_rpow (2*Cenv) (by norm_num : (0:ℝ)<2)),
    eventually_dysonPadded_mixed_margins hδ hβ.le hβ₁ hd hL.le] with n hGOE hLaw hPole hChart hTail hPoly hCap hMargin
  intro G g t₀ N M κ i₀ p P outer gap Iη hG hGδ hg htL htU hGerr
  have hn : 0 < n+1 := Nat.succ_pos n
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hG₁ : G ≤ 1 := hGδ.trans (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by linarith only [hδ]))
  have hSq := inv_dimension_le_lsy_bulk_sq hn hδ.le hg htL htU
  have ht : 0 < t₀ := ((mul_pos (Real.rpow_pos_of_pos hN δ) (Real.rpow_pos_of_pos hN (δ-1))).trans_le
    (mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hN.le δ))).trans_le htL
  have ht₁ : t₀ ≤ 1 := htU.trans (mul_le_one₀ (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by linarith only [hδ]))
    (sq_nonneg G) (by simpa only [one_pow] using pow_le_pow_left₀ hG.le hG₁ 2))
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  have hκB := dysonPaddedEnergyScale_bounds n
  have hp : p ∈ Icc (0:ℝ) 1 := by unfold p; split <;> norm_num
  obtain ⟨k,lo,hi,f,hLo,hHi,hL',hH',hLCoord,hHCoord,hk,hK,hf,hRank,hWin,hFL,hFR,hChart⟩ :=
    hChart G t₀ hG hG₁ hSq ht ht₁
  obtain ⟨good₀,hMeas₀,hTail₀,hGood⟩ := hGOE
  let Ω := UpperEntries (n+1) × UpperEntries (n+1)
  let x (b : Bool) (w : Ω) := dysonPaddedMatrixStarts b w
  let simple : Set Ω := {w | ∀ b, StrictMono (x b w)}
  have hx (b : Bool) : Measurable (x b) := by
    cases b
    · exact (continuous_ascendingGOEEigenvalues (n+1)).measurable.comp measurable_snd
    · exact (continuous_ascendingGOEEigenvalues (n+1)).measurable.comp measurable_fst
  have hsMeas : MeasurableSet simple := by
    have he : simple = ⋂ b, ⋂ i, ⋂ j, if i < j then {w : Ω | x b w i < x b w j} else univ := by
      ext w
      simp only [simple,mem_ofPred_eq,StrictMono,mem_iInter]
      refine forall_congr' fun b => forall_congr' fun i => forall_congr' fun j => ?_
      by_cases hij : i < j <;> simp [hij]
    rw [he]
    refine MeasurableSet.iInter fun b => MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    split_ifs
    · exact measurableSet_lt ((measurable_pi_apply i).comp (hx b)) ((measurable_pi_apply j).comp (hx b))
    · exact MeasurableSet.univ
  have hAEx (b : Bool) : ∀ᵐ w ∂P, StrictMono (x b w) := by
    cases b
    · exact measurePreserving_snd.quasiMeasurePreserving.ae (goe_ae_strictMono_ascendingGOEEigenvalue (n+1))
    · exact measurePreserving_fst.quasiMeasurePreserving.ae (goe_ae_strictMono_ascendingGOEEigenvalue (n+1))
  let good := good₀ ∩ simple
  have hGoodMeas : MeasurableSet good := hMeas₀.inter hsMeas
  have hEq : goodᶜ =ᵐ[P] good₀ᶜ := by
    filter_upwards [ae_all_iff.2 hAEx] with w hw
    have hw' : w ∈ simple := hw
    simp [good,hw']
  have hGoodTail : P.real goodᶜ ≤ M^(-D) := (measureReal_congr hEq).trans_le (hTail₀.trans hTail)
  let lo' := dysonPaddedRank i₀ lo
  let hi' := dysonPaddedRank i₀ hi
  let mid := dysonPaddedMiddle n
  let F := dysonPaddedLabel i₀ f
  have hFC := hChart.jointContinuous.comp
    ((continuous_const : Continuous (fun _ : ℝ => (0:ℝ))).prodMk continuous_id)
  have hF : Continuous F := hFC
  have hMid : mid ∈ Icc lo' hi' := ⟨hL'.le,hH'.le⟩
  have hCut : lo' < hi' := hL'.trans hH'
  have hAdj : ∀ α : ℝ, affineSpectralPosition F (fun z => F z-F z) α = F := by
    intro α
    funext j
    simp [affineSpectralPosition]
  let o (b : Bool) (w : Ω) := dysonPaddedAdaptiveOuter outer (x b w)
  let X (b : Bool) (w : Ω) := dysonPaddedCenteredInput i₀ (o b w) gap 0 (x b w)
  let v (α : ℝ) (w : Ω) := affineSpectralPosition (X false w) (fun j => X true w j-X false w j) α
  let μ (w : Ω) (α : ℝ) := interpolationReferenceMeasure p lo' hi' F (v α w)
  have hGap : 0 < gap := by unfold gap; positivity
  have hOuter : 1 ≤ outer := by
    unfold outer
    linarith only [Real.one_le_rpow hN₁ (by norm_num : (0:ℝ) ≤ 205)]
  have hOut (b : Bool) (w : Ω) : 1 ≤ o b w := hOuter.trans (le_max_left ..)
  have hRanked (i : Fin (n+1)) (hi : i ∈ Icc lo hi) : |f i| ≤ 1/2 ∧ semicircleCumulativeMass (f i) = ((i:ℝ)+p)/N := by
    have h := hRank i ⟨by exact_mod_cast hi.1,by exact_mod_cast hi.2⟩
    exact ⟨h.1.trans (by linarith only [hG₁]),h.2⟩
  have hSmall : N^(β-1) ≤ G := (le_mul_of_one_le_left (Real.rpow_nonneg hN.le _)
    (by linarith only [Real.pi_gt_three] : 1 ≤ 88*Real.pi)).trans hGerr
  have hR : 0 < κ*G := mul_pos hκ hG
  have hReduced : κ*G ≤ N^(-δ) := (mul_le_of_le_one_left hG.le hκB.2).trans hGδ
  have hWide (u : ℝ) (hu : u ∈ Icc (lo':ℝ) (hi':ℝ)) : |F u| ≤ κ*G/4 :=
    (hWin u hu).trans (by linarith only [hR])
  have hD₀ := hChart.center 0 (left_mem_Icc.mpr zero_le_one)
  have hDer := hChart.chart 0 (left_mem_Icc.mpr zero_le_one)
  obtain ⟨hTime,_,hTR,hRoot,hMesh,_⟩ := hMargin G g t₀ hG hG₁ hg htL htU
  refine ⟨k,lo,hi,f,good,hL',hH',hLCoord,hHCoord,hk,hK,hf,hRank,hFL,hFR,hChart,hGoodMeas,hGoodTail,?_⟩
  intro w hw
  have hxData (b : Bool) := hGood w hw.1 b
  have hxStrict (b : Bool) : StrictMono (x b w) := hw.2 b
  have hMono (b : Bool) : Monotone (X b w) := by
    have h := strictMono_dysonPaddedAdaptiveStart i₀ outer hGap (hxStrict b)
    intro i j hij
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (h.monotone hij) 0) hκ.le
  have hMatch (b : Bool) (j : Fin (2*n+1)) (hj : j ∈ Icc lo' hi') : |X b w j-F j| ≤ κ*N^(β-1) := by
    refine abs_dysonPaddedCenteredInput_sub_label_le i₀ lo hi (x b w) f ?_ j hj
    intro i hi'
    rw [sub_zero]
    exact (hxData b).1 i (f i) p (hRanked i hi').1 hp (hRanked i hi').2
  have hRerror := dysonPadded_scale_rank_error_le n hβ.le
  have hMatch' (b : Bool) (j : Fin (2*n+1)) (hj : j ∈ Icc lo' hi') := (hMatch b j hj).trans hRerror
  have hCap' (b : Bool) (i : Fin (n+1)) : |x b w i| ≤ N^2+1 :=
    ((hxData b).2.2.2.2 i).trans (by exact (by simpa only [Real.rpow_two,N] using hCap : 2*Cenv≤N^2).trans (le_add_of_nonneg_right zero_le_one))
  have hBounds := hPoly (fun _ => i₀) (fun b => x b w)
    (by simpa only [Real.rpow_two] using hCap' true) (hxData false).2.2.2.2
  simp only [show (5:ℝ)+200=205 by norm_num] at hBounds
  have hUp (b : Bool) (η : ℝ) (hη : G ≤ η) : (stieltjesVector (x b w) ⟨0,η⟩).im ≤ 3 :=
    (hxData b).2.1 ⟨0,η⟩ (hSmall.trans hη)
  have hLow (b : Bool) (η : ℝ) (hη : η ∈ Icc G 11) : lower ≤ (stieltjesVector (x b w) ⟨0,η⟩).im :=
    (hxData b).2.2.1 η ⟨hGerr.trans hη.1,hη.2⟩
  have hNativeRank := (hxData false).2.2.2.1
  have hAnchor (b : Bool) := dysonPadded_nativeCenterPoisson_bounds (E:=0) i₀ (x b w) hGap.le
    (by simpa only [abs_zero,zero_add] using hOut b w) hG
    (by simpa only [sub_zero] using hUp b) (by simpa only [sub_zero] using hLow b)
  have hFloor (η : ℝ) (hη : η ∈ Icc (κ*G) (1/4:ℝ)) : lower ≤ (stieltjesVector (X true w) ⟨0,η⟩).im :=
    (hAnchor true).2 η ⟨hη.1,hη.2.trans (by linarith only [hκB.1])⟩
  have hUpper (b : Bool) (η : ℝ) (hη : κ*G ≤ η) : (stieltjesVector (X b w) ⟨0,η⟩).im ≤ 4 := by
    simpa only [show (3:ℝ)+1=4 by norm_num] using (hAnchor b).1 η hη
  refine ⟨fun b => ⟨hxStrict b,hCap' b,hBounds.1 b⟩,hBounds.2,?_⟩
  intro α hα
  have hPol := hPole hCut hMid hp.1 hp.2 i₀ rfl (o false w) gap (x false w) (hMono true)
    (fX:=F) (fY:=F) hα hR hReduced hTime (mul_le_mul_of_nonneg_left hSmall hκ.le)
    hNativeRank hD₀.1 hWide hWide hFL hFL hFR hFR (hUpper true) hFloor hTR hRoot hMesh
    (hMatch' true) (hMatch' false) (hMono false) (hUpper false)
    ((hAdj α).symm ▸ hF.measurable) ((hAdj α).symm ▸ hF.continuousOn) ((hAdj α).symm ▸ hDer.1)
    ((hAdj α).symm ▸ hDer.2.1) ((hAdj α).symm ▸ hDer.2.2)
  simp only [hAdj α] at hPol
  refine ⟨hPol.1,hPol.2.1,hPol.2.2.2.2.2,?_⟩
  intro s hs hST
  have hNode := hLaw hCut hMid hp.1 hp.2 i₀ i₀ rfl (o true w) (o false w) gap 0 G g t₀ (x true w) (x false w)
    hGap.le (by simpa only [abs_zero,zero_add] using hOut true w) (hOut false w)
    hG hGδ hg htL htU (by simpa only [abs_zero] using hG.le) (hUp true) (hUp false) (hLow true)
    (fX:=F) (fY:=F) hα hNativeRank hD₀.1 hWide hWide hFL hFL hFR hFR
    (hMono true) (hMono false) (hMatch true) (hMatch false)
    ((hAdj α).symm ▸ hF.measurable) ((hAdj α).symm ▸ hF.continuousOn) ((hAdj α).symm ▸ hDer.1)
    ((hAdj α).symm ▸ hDer.2.1) ((hAdj α).symm ▸ hDer.2.2) s hs hST
  simpa only [hAdj α] using hNode

end LevyProbe
