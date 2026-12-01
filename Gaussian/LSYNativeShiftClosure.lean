module

public import Gaussian.LSYNativeDeterministicComparison
public import Gaussian.LSYDeformedObservedShiftDamping
public import Gaussian.LSYOriginalSequenceFourierObservation
public import Gaussian.LSYAuxiliaryGOECanonicalRows
public import Gaussian.LSYAuxiliaryGOEActualExpectations
public import Gaussian.LSYOriginalAuxiliaryShiftCharacteristic
public import Gaussian.LSYOriginalNativeShiftMarginalTails
public import Gaussian.LSYAngularShiftFourierWindow
public import Gaussian.LSYShiftExactComparisonPowers
public import Gaussian.LSYShiftFourierCentralComparison

/-! Assemble both fixed-energy comparisons with the same original Fourier amplitude. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff NNReal Topology

namespace LevyProbe

set_option maxHeartbeats 3000000 in
/-- The original deterministic centered comparison follows from the deformed
characteristic residual bound and the auxiliary Dyson endpoint estimate on the
original carriers. -/
theorem lsyNativeDeterministicComparison_of_actual_shift_inputs
    {d A ω₀ ω₁ : ℝ} (hd : 0 < d) (hA : 1 < A)
    (hω₀ : ω₀ ≤ min 1 (2*d)) (hω₁ : 0 < ω₁) (hSep : ω₁ < ω₀/3)
    (hArea : LSYDeformedNativeAreaRate A ω₀ ω₁)
    (hAux : ∀ D ≥ (0:ℝ), LSYAuxiliaryGOEActualEndpoint ω₀ ω₁ D) :
    LSYNativeDeterministicComparison d A ω₁ := by
  intro u G g s time E ix hData k hk F hF hFC
  cases k with
  | zero => omega
  | succ k =>
    let K := ((k+1:ℕ):ℝ)
    let D := K+10
    let τ := d/2
    let ρ₀ := semicircleDensity 0
    let density := ρ₀.toNNReal
    let εa := min (ω₁/120) ((ω₀/2-ω₁)/64)
    let ωℓ := ω₁+3*εa
    let α := εa/4
    let δseed := ω₁/200
    let qz := ω₁/64
    have hρ₀ : 0 < ρ₀ := by dsimp only [ρ₀]; rw [semicircleDensity_zero]; positivity
    have hρ : 0 < density := Real.toNNReal_pos.mpr hρ₀
    have hω₀d := hω₀.trans (min_le_right _ _)
    have hω₀₁ := hω₀.trans (min_le_left _ _)
    have hτ : 0 < τ := half_pos hd
    have hClockSlack : ω₁+τ < 2*d := by dsimp only [τ]; linarith only [hd,hω₀d,hSep]
    have hD : 0 < D := by dsimp only [D,K]; positivity
    have hD₁ : 1 ≤ D := by
      dsimp only [D,K]
      linarith only [Nat.cast_nonneg (α:=ℝ) (k+1)]
    obtain ⟨S,B,_,hB,L,hTest,hSupport,hLip⟩ :=
      exists_compactSmoothFactorialTest_bounds (hF.of_le (by simp)) hFC
    obtain ⟨θ,Cobs,hθ,hCobs,hObserve⟩ :=
      exists_eventually_lsy_originalSequence_fourierObservation hd hA hτ hD.le hω₀ hω₁ hSep
        hClockSlack hData hLip hTest hSupport
    obtain ⟨cx,hcx,Cx,hCx,c,hc,hDeformed⟩ :=
      exists_eventually_lsy_deformedObservedShift_angularDamping hd hA hD.le hω₀ hω₁ hSep hArea
    obtain ⟨_,⟨cz,Cz,hcz,hCz,hGOE⟩,hMean⟩ :=
      eventually_goe_lsyOriginalAuxiliaryShift_gaussian_log_bounds hω₀₁ hω₁ hSep hρ
    obtain ⟨hAuxObs,Arow,r,hArow,hr,hr₁,hAuxRows⟩ :=
      exists_eventually_lsy_auxiliaryGOE_canonicalRows hω₁ (hAux D hD.le)
    have hSeed : 0 < δseed := by dsimp only [δseed]; positivity
    have hqz : 0 < qz := by dsimp only [qz]; positivity
    obtain ⟨ε,e,hε,he,hWindow⟩ := exists_eventually_lsy_angularShift_fourierWindow
      (σx:=δseed) (σz:=qz) (Cz:=Cz) (cz:=cz) hSeed hqz hc hD hCx.le hcx.le hcz.le
    let obs := min (min d (ω₁/2)) (εa/8)
    have hObs : 0 < obs := lt_min (lt_min hd (half_pos hω₁)) hAuxObs
    obtain ⟨q,p,η,σ,Sfreq,hq,hqObs,hqHalf,hp,hη,hσ,hSfreq,hSmall,hHeat,hKRate,hZRate,hXRate,
      hDampX,hDampZ,χ,κHeat,hχM,hχ,hχC,hRange,hCut,hχSupp,hκ,hκCut,hκSupp,hκRate⟩ :=
      exists_lsy_shift_exact_comparison_powers (k:=k) hObs hθ (lt_min he hD)
        (show 0 < 3*qz by positivity) hr hcx hcz hCz.le
    have hqD : q ≤ min d (ω₁/2) := hqObs.le.trans (min_le_left _ _)
    have hqAux : q < εa/8 := hqObs.trans_le (min_le_right _ _)
    have hrD := hr₁.trans hD₁
    obtain ⟨Bχ,hBχ,hGoeObserve⟩ := exists_eventually_lsy_auxiliaryGOE_actual_expectations
      hF hFC hLip hTest hSupport hχ hχC hArow.le
    obtain ⟨C,hC,hCompare⟩ := exists_eventually_lsy_centralFactorialComparison
      hq hqHalf hp hHeat hε hF hFC χ hχM hχ hχC hRange hCut hκ hκCut hSfreq.le hCz.le hκSupp hκRate
      (show 0 ≤ Cx+4 by positivity) (show 0 ≤ Cz+1 by positivity)
      (by norm_num : 0 ≤ (1:ℝ)) (by norm_num : 0 ≤ (1:ℝ)) hBχ hCz.le
    obtain ⟨Cmean,hCmean,hMean⟩ := hMean (q/4) (by positivity)
    let γ := K*q
    change γ < θ at hSmall
    change p+η+γ < r at hKRate
    change p+η+γ < 3*qz at hZRate
    change p+γ < min e D at hXRate
    let Xerr (n : ℕ) := 3^(k+1)*(L:ℝ)*Cobs*((n+1:ℕ):ℝ)^(γ-θ)+28*B*((n+1:ℕ):ℝ)^(K-D)
    let Zerr (n : ℕ) := 3^(k+1)*(L:ℝ)*Arow*((n+1:ℕ):ℝ)^(γ-r)+4*B*((n+1:ℕ):ℝ)^(K-D)
    let error (n : ℕ) := Xerr n+C*((n+1:ℕ):ℝ)^(-p)+Zerr n
    have hSucc : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
    let hNlim := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hSucc
    have hPowLimit (a : ℝ) (ha : a < 0) :
        Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)^a) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp hNlim
      simpa only [Function.comp_def,neg_neg] using h
    have hError : Tendsto error atTop (𝓝 0) := by
      have hX := ((hPowLimit (γ-θ) (by linarith only [hSmall])).const_mul
        (3^(k+1)*(L:ℝ)*Cobs)).add
        ((hPowLimit (K-D) (by dsimp only [D]; linarith)).const_mul (28*B))
      have hY := ((hPowLimit (γ-r) (by linarith only [hKRate,hp,hη])).const_mul
        (3^(k+1)*(L:ℝ)*Arow)).add
        ((hPowLimit (K-D) (by dsimp only [D]; linarith)).const_mul (4*B))
      have hZ := (hPowLimit (-p) (neg_lt_zero.mpr hp)).const_mul C
      simpa only [error,Xerr,Zerr,mul_zero,add_zero] using hX.add hZ |>.add hY
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hError
    have hReserve := hData.eventually_observed_time_reserve hω₀d hClockSlack
    have hMarg := eventually_lsy_original_native_rawShift_marginal_tails hd hA hq hω₀ hω₁ hSep hD.le
    unfold LSYDeterministicComparisonData at hData
    filter_upwards [hData,hReserve,hObserve q hq hqD,hAuxRows q hq.le hqAux,hDeformed,hGOE,hMean,
      hSucc.eventually hWindow,hGoeObserve hq hqHalf hrD,hSucc.eventually hCompare,hMarg,
      hSucc.eventually (eventually_shortRangeConstant_le_nat_rpow Cmean (show 0 < q/4 by positivity)),
      hSucc.eventually (eventually_shortRangeConstant_le_nat_rpow (2*σ) hε)]
      with n hData hReserve hObsX hRowZ hDeformed hGOE hMean hWindow hGoeObserve hCompare hMarg hMeanPow hBandPow
    let N := ((n+1:ℕ):ℝ)
    let M := ((2*n+1:ℕ):ℝ)
    let κ := dysonPaddedEnergyScale n
    let h := M^(ω₁-1)/κ
    let jump := (M^ωℓ*(M*(density:ℝ))⁻¹/κ).toNNReal
    let f := goeShiftRawHeatProfileTest h.toNNReal density jump (M^(ω₁-1)*M^α/κ)
    let aX := ∑ j : Fin (n+1), f (freeClassicalLocation (u n) (s n) j)
    let aY := ∑ j : Fin (n+1), f (lsyGOEClassicalLocation j)
    obtain ⟨hG,hg,hReg,_,hDiag,hs,hsLo,htUp,_,ht,_,hClock,hIx,hDensity,_,_,_⟩ := hData
    obtain ⟨hsBase,_,_⟩ := hReserve
    have hN : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr (Nat.succ_pos n)
    have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
    have hh : time n = h := (eq_div_iff hκ.ne').mpr (by rw [mul_comm]; exact hClock)
    have hh₀ : 0 ≤ h := hh ▸ ht.le
    have hRLab : time n*M^α = M^(ω₁-1)*M^α/κ := by rw [hh]; dsimp only [h]; ring
    have hG₁ : G n ≤ 1 := hG.2.trans (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hd.le))
    have hsUp : s n ≤ N^(-d)*(G n)^2 := (le_add_of_nonneg_right ht.le).trans htUp
    let νx := (gaussianFrom (u n) (s n)).map (fun w => shiftSpectralStatistic f w-aX)
    let νz := (goe (n+1)).map (fun w => shiftSpectralStatistic f w-aY)
    let P₀x := (gaussianFrom (u n) (s n)).prod (goe (n+1))
    let P₀z := (goe (n+1)).prod (goe (n+1))
    let μ := lsyFourierNativeReferenceLaw (n+1) h ρ₀ 0 f aY
    obtain ⟨tX,Qₓ,hQₓ,Rₓ,hLawX,hRefX,hIndX,hObsX⟩ := hObsX
    obtain ⟨Qz,hQz,Z,gz,ζz,good,hZ,hRefZ,hLawZ,hIndZ,hGood,hTail,hRow⟩ := hRowZ
    let _ : IsProbabilityMeasure Qₓ := hQₓ
    let _ : IsProbabilityMeasure Qz := hQz
    let _ : IsProbabilityMeasure (gaussianFrom (u n) (s n)) := gaussianFrom_probability _ _
    let Pₓ := P₀x.prod Qₓ
    let Pz := P₀z.prod Qz
    let Ω := (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n
    let t : Icc (0:ℝ) ((1:ℝ≥0):ℝ) := ⟨time n,tX⟩
    let fx := goeShiftRawHeatProfileTest (time n).toNNReal density jump (time n*M^α)
    let ax := ∑ j : Fin (n+1), fx (freeClassicalLocation (u n) (s n) j)
    let ay := ∑ j : Fin (n+1), fx (lsyGOEClassicalLocation j)
    let ζₓ (w : Ω) := shiftSpectralStatistic fx w.1.1-ax
    let gₓ (w : Ω) := ((fun j => N*ρ₀*Rₓ.nativePath false w t j),shiftSpectralStatistic fx w.1.2-ay)
    have hf : fx = f := by unfold fx f; rw [hRLab,hh]
    have hax : ax = aX := by unfold ax aX; rw [hf]
    have hay : ay = aY := by unfold ay aY; rw [hf]
    have hLawImage : (gaussianFrom (u n) (s n)).map (fun w => shiftSpectralStatistic fx w-ax) = νx := by
      rw [hf,hax]
    have hRefImage : lsyFourierNativeReferenceLaw (n+1) (time n) ρ₀ 0 fx ay = μ := by
      rw [hh,hf,hay]
    have hLawₓ : HasLaw ζₓ νx Pₓ := by rw [← hLawImage]; exact hLawX
    have hRefₓ : HasLaw gₓ μ Pₓ := by rw [← hRefImage]; exact hRefX
    have hLawz : HasLaw ζz νz Pz := hLawZ
    have hRefz : HasLaw gz μ Pz := hRefZ
    let _ : IsProbabilityMeasure μ := by
      rw [← hRefz.map_eq]
      exact (Measure.isProbabilityMeasure_map_iff hRefz.aemeasurable).mpr inferInstance
    have hMapX : Pₓ.map ζₓ = νx := hLawₓ.map_eq
    have hMapZ : Pz.map ζz = νz := hLawz.map_eq
    let smoothed := goeShiftHeatProfileTest h.toNNReal density jump (M^(ω₁-1)*M^α/κ)
    let b := (∫ w, shiftSpectralStatistic smoothed w ∂(goe (n+1)))-aY
    let v := goeShiftGaussianVariance smoothed
    obtain ⟨_,hVarLo,hVarHi,hCFz⟩ := hGOE
    have hCFz' (a : ℝ) (ha : |a| ≤ N^qz) :
        ‖charFun νz a-charFun (gaussianReal b v) a‖ ≤ Cz*N^(-(3*qz)) := by
      simpa only [νz,sum_lsyShift_classicalCompensated_eq_statistic,qz,show -3*ω₁/64=-(3*(ω₁/64)) by ring]
        using hCFz a ha
    have hCFx (a : ℝ) (ha : |a| ≤ N^δseed) :
        ‖charFun νx a‖ ≤ N^(-(cx/2)*a^2)+|a| *(Cx*N^(-c)/(2*Real.pi))+3*N^(-D) := by
      simpa only [νx,sum_lsyShift_classicalCompensated_eq_statistic] using
        hDeformed (u n) (G n) (g n) (s n) hG.1 hG₁ hg.1 hsLo hsUp hsBase hReg hDiag a ha
    have hMeanBound : |b| ≤ N^(q/2) := by
      have h := hMean.trans (mul_le_mul_of_nonneg_right hMeanPow (Real.rpow_nonneg hN.le _))
      exact h.trans_eq (by rw [← Real.rpow_add hN]; congr 1; ring)
    have hWindow (ξ : ℝ) (hξ : |ξ| ≤ N^ε) := hWindow νx νz b v hVarLo hCFx hCFz' ξ hξ
    have hDampₓ (ξ : ℝ) (hξ : σ < |ξ|) (hWin : |ξ| ≤ N^ε) :
        ‖charFun (Pₓ.map ζₓ) (2*Real.pi*ξ)‖ ≤ (Cx+4)*N^(-(p+γ)) := by
      rw [hMapX]
      refine ((hWindow ξ hWin).2 hσ.le hξ.le).1.trans ?_
      have hv := Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg hDampX.le)
      have he' := Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg (hXRate.le.trans (min_le_left _ _)))
      exact (add_le_add hv (mul_le_mul_of_nonneg_left he' (by positivity))).trans_eq (by ring)
    have hDampz (ξ : ℝ) (hξ : σ < |ξ|) (hWin : |ξ| ≤ N^ε) :
        ‖charFun (Pz.map ζz) (2*Real.pi*ξ)‖ ≤ (Cz+1)*N^(-(p+γ)) := by
      rw [hMapZ]
      refine ((hWindow ξ hWin).2 hσ.le hξ.le).2.trans ?_
      have hv := Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg hDampZ.le)
      have hz' := Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg (by linarith only [hZRate,hη] : p+γ ≤ 3*qz))
      exact (add_le_add hv (mul_le_mul_of_nonneg_left hz' hCz.le)).trans_eq (by ring)
    have hNormal (ξ : ℝ) (hξ : ξ ∈ tsupport (fun ξ => (χ ξ:ℂ))) :
        ‖charFun (Pz.map ζz) (2*Real.pi*ξ)-charFun (gaussianReal b v) (2*Real.pi*ξ)‖ ≤
          Cz*N^(-(p+η+γ)) := by
      rw [hMapZ]
      exact (hWindow ξ ((abs_le.mpr (hχSupp hξ)).trans hBandPow)).1.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg hZRate.le)) hCz.le)
    obtain ⟨_,_,hTailX,hTailZ⟩ :=
      hMarg (u n) (G n) (g n) (s n) hG.1 hG.2 hg.1 hReg hsLo hsUp hsBase hDiag (ix n) hIx hDensity
    have hTailRate : N^(-D) ≤ N^(-(p+γ)) :=
      Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg (hXRate.le.trans (min_le_right _ _)))
    have hProbX : (Pₓ.map ζₓ).real {a | N^(q/2) < |0+a|} ≤ 1*N^(-(p+γ)) := by
      rw [hMapX,one_mul]
      simp only [zero_add]
      apply le_trans _ hTailRate
      simpa only [νx,sum_lsyShift_classicalCompensated_eq_statistic] using hTailX
    have hProbZ : (Pz.map ζz).real {a | N^(q/2) < |0+a|} ≤ 1*N^(-(p+γ)) := by
      rw [hMapZ,one_mul]
      simp only [zero_add]
      apply le_trans _ hTailRate
      simpa only [νz,sum_lsyShift_classicalCompensated_eq_statistic] using hTailZ
    obtain ⟨hObsZ,hOnBand⟩ := hGoeObserve hh₀ hZ hRefz.aemeasurable hLawz.aemeasurable hGood hTail
      (hRow.mono fun w hw => hw k)
    have hBand s (_hs : |s| ≤ 5*N^(q/2)) := (hOnBand s).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁
        (by linarith only [hKRate] : γ-r ≤ -(p+η))) hBχ)
    have hFinal := hCompare Pₓ Pz μ gₓ gz ζₓ ζz hRefₓ hRefz hLawₓ.aemeasurable hLawz.aemeasurable hIndX hIndZ
      v b 0 0 hVarHi hMeanBound hDampₓ hDampz hProbX hProbZ hBand hNormal
      (gaussianFrom (u n) (s n+time n)) (goe (n+1)) (E n) 0 ρ₀ ρ₀ (Xerr n) (Zerr n)
      (by simpa only [zero_add,Xerr,γ,K,mul_comm q K,add_sub_assoc] using hObsX)
      (by simpa only [Zerr,γ,K] using hObsZ)
    exact hFinal

end LevyProbe
