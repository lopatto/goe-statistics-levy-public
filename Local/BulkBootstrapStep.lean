module

public import Local.BulkBootstrapPoint
import Local.BulkApproxFixedPoint
import Local.BulkBootstrapRates
import Local.BulkScalarStability
import Local.BulkStepGeometry
import Local.BulkTraceConcentration
import Local.BulkTraceMean
import Local.LambdaInduction

/-! One downward step in the bulk local law, on the actual removed array. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Real Topology

namespace LevyProbe

/-- `localz1z0`: the conditional recurrence in the bulk bootstrap. The previous point
supplies both the trace margin and the deterministic fixed-point radius. -/
theorem eventually_bulkPoint_step {α : ℝ} (hα : α ∈ Ioo 1 2)
    (p : Cutoffs α) (law : EntryLaw α) {lo hi q H κ : ℝ}
    (hzero : 0 ∉ Icc lo hi) (hq₀ : 0 ≤ q) (hqν : q < p.ν) (hH : 0 < H)
    (hκ : 0 < κ) (hκ₁ : κ < α*(1-2*q)/8)
    (hκ₂ : κ < 2*removalComparisonExponent p.toRemovalCutoff) (hκ₃ : κ < 1/2-q) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ E ∈ Icc lo hi, ∀ η η₀ : ℝ,
      (n : ℝ)^(-q) ≤ η → η ≤ η₀ → η₀ ≤ H → η₀-η ≤ (n : ℝ)^(-5 : ℝ) →
      let μ := removedLaw p law n
      μ.real (bulkPointGood p law E η₀ κ)ᶜ ≤ (n : ℝ)^(-20 : ℝ) →
      μ.real ((bulkPointGood p law E η κ)ᶜ \ (bulkPointGood p law E η₀ κ)ᶜ) ≤
        C*Real.exp (-(Real.log n)^2/C) := by
  have hα₀ := zero_lt_one.trans hα.1
  have hp : 0 < α/2 := half_pos hα₀
  have hp₁ : α/2 < 1 := by linarith [hα.2]
  have hq : q < 1/2 := hqν.trans p.ν_lt_half
  obtain ⟨a,B,ha,hB,hNorm⟩ := exists_bulkCorridor_norm_bounds hzero hH.le
  obtain ⟨r,A,hr,hA,hStable⟩ := exists_bulkCompact_residual_bound hα.1 hα.2 ha hB
  obtain ⟨ε,hε,hPos⟩ := bulk_corridor_im_stieltjes_bounds hα₀ hα.2 lo hi H hH.le
  let W := closedBall (0 : ℂ) B ∩ {z : ℂ | 0 ≤ z.im}
  have hW : IsCompact W := (isCompact_closedBall 0 B).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨s,hs,hUniform⟩ := uniform_fixedPoint_on_compact hα₀ hα.2 hW
    (fun z hz => hz.2) (half_pos hr)
  let e := min ε (2*ε)⁻¹
  have he : 0 < e := lt_min hε (inv_pos.mpr (by positivity))
  let b := 1/(4*A)
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨CLam,hCLam,hΛ⟩ := eventually_measureReal_lambda_compl_le hα p law hq₀ hq hqν hε
  let C := max (CLam+4) (max CLam 1)
  have hC : 0 < C := (by linarith only [hCLam] : 0 < CLam+4).trans_le (le_max_left _ _)
  have hCC : CLam ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁ : 1 ≤ C := (le_max_right CLam 1).trans (le_max_right _ _)
  have hCsum : CLam+4 ≤ C := le_max_left _ _
  refine ⟨C,hC,?_⟩
  have hRate := eventually_bulkBootstrapStep_bounds hα₀ hq hκ he hr hs
  have hApprox := eventually_bulkApproxFixedPoint_le_rpow hα hq hH ha p law hb hκ₁ hκ₂
  have hDeviation := eventually_bulk_traceDeviation_le hκ₃
  have hFast := eventually_bulkBootstrap_logTail_lt hCLam 10
  have hSize := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hSize
  filter_upwards [hRate,hApprox,hDeviation,hΛ,hFast,
    hLog.eventually_ge_atTop (1 : ℝ)] with n hRate hApprox hDev hΛ hFast hlog
  intro E hE η η₀ hFloor hDown hHeight hstep μ hPrev
  obtain ⟨hn₂,hMomentRate,hRadiusRate,hStepRate⟩ := hRate
  let N := (n : ℝ)
  have hn : 0 < n := by omega
  have hN : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN₀ : 0 < N := Nat.cast_pos.mpr hn
  have hη : 0 < η := (Real.rpow_pos_of_pos hN₀ _).trans_le hFloor
  have hη₀ : 0 < η₀ := hη.trans_le hDown
  have hTop : η ≤ H := hDown.trans hHeight
  have hPrevStrict : μ.real (bulkPointGood p law E η₀ κ)ᶜ < 1 := by
    refine hPrev.trans_lt ?_
    have hN₂ : 1 < N := by
      change (1 : ℝ) < (n : ℝ)
      exact_mod_cast (show 1 < n by omega)
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hN₂
      (by norm_num : (-20 : ℝ) < 0)
  let z : ℂ := (E : ℂ)+Complex.I*(η : ℂ)
  let z₀ : ℂ := (E : ℂ)+Complex.I*(η₀ : ℂ)
  have hz : z.im = η := by simp [z,Complex.mul_im]
  have hz₀ : z₀.im = η₀ := by simp [z₀,Complex.mul_im]
  have hzWays := hNorm E hE η ⟨hη.le,hTop⟩
  have hz₀Ways := hNorm E hE η₀ ⟨hη₀.le,hHeight⟩
  have hzW : z ∈ W := ⟨by simpa only [mem_closedBall,dist_zero_right] using hzWays.2, by change 0 ≤ z.im; rw [hz]; exact hη.le⟩
  have hz₀W : z₀ ∈ W := ⟨by simpa only [mem_closedBall,dist_zero_right] using hz₀Ways.2, by change 0 ≤ z₀.im; rw [hz₀]; exact hη₀.le⟩
  have hdist : ‖z-z₀‖ = η₀-η := by
    have heq : z-z₀ = Complex.I*((η-η₀ : ℝ) : ℂ) := by dsimp [z,z₀]; push_cast; ring
    rw [heq,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hDown),neg_sub]
  have hdistN : ‖z-z₀‖ ≤ N^(-5 : ℝ) := hdist.trans_le hstep
  obtain ⟨hVar,hInv⟩ := bulkBootstrap_height_bounds hn hFloor hDown (norm_nonneg (z-z₀)) hdistN
  have hI0 : |(stieltjes α z).im| ≤ N^q :=
    (Complex.abs_im_le_norm _).trans
      ((norm_stieltjes_le_inv_height hα₀ hα.2 (hz ▸ hη)).trans (by simpa only [hz] using hInv))
  have hMeanNear := abs_expectedImTrace_sub_of_bulkPointGood hα₀ hα.2 p law hn E E η η₀ κ hη hη₀
  dsimp only at hMeanNear
  have hMean :
      |(∫ x, (traceResolvent x E η).im ∂μ) - (stieltjes α z).im| ≤ e := by
    refine hMeanNear.trans ?_
    refine le_trans ?_ hMomentRate
    apply add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hVar (by norm_num))) _
    exact mul_le_mul (by linarith only [hInv,hI0]) hPrev measureReal_nonneg (by positivity)
  obtain ⟨hLower,hUpper⟩ := hPos E hE η ⟨hη,hTop⟩
  have hImgLo : ε ≤ ∫ x, (traceResolvent x E η).im ∂μ := by
    have hM := (abs_le.mp hMean).1
    have he' : e ≤ ε := min_le_left _ _
    exact by linarith only [hM,hLower,he']
  have hImgHi : (∫ x, (traceResolvent x E η).im ∂μ) ≤ ε⁻¹ := by
    have hM := (abs_le.mp hMean).2
    have he' : e ≤ (2*ε)⁻¹ := min_le_right _ _
    have hEq : (2*ε)⁻¹+(2*ε)⁻¹ = ε⁻¹ := by field_simp; norm_num
    exact by linarith only [hM,hUpper,he',hEq]
  let ℓ := (Real.log n)^(-30/(α-1))
  let LamBad := (cavityDenominatorLevelGood p.toRemovalCutoff (n := n) 0 E η ℓ)ᶜ
  have hLam : (coupledUpperPairs law n).real LamBad ≤ CLam*Real.exp (-(Real.log n)^2/CLam) :=
    hΛ E η hη hFloor hImgLo hImgHi
  have hLamSmall : (coupledUpperPairs law n).real LamBad ≤ N^(-10 : ℝ) :=
    hLam.trans hFast.le
  have hMoveY : ‖fixedPoint α z-fixedPoint α z₀‖ < r/2 :=
    hUniform z hzW z₀ hz₀W (hz ▸ hη) (hz₀ ▸ hη₀) (hdistN.trans_lt hStepRate)
  have hYPrev := bulkPointGood_mean_of_positive_probability p law E η₀ κ hPrevStrict
  let X (i : Fin n) := bulkDiagonalPowerMean p law i E η 1
  let Y (i : Fin n) := bulkDiagonalPowerMean p law i E η (α/2)
  have hXY (i : Fin n) :
      ‖Y i-fixedPoint α z‖+‖Complex.I*X i-stieltjes α z‖ ≤ (1/2)*N^(-κ) := by
    have hYMove := norm_bulkDiagonalPowerMean_sub_spectral_le p law i E E η η₀ hη hη₀ hp hp₁
    have hYMove' : ‖Y i-bulkDiagonalPowerMean p law i E η₀ (α/2)‖ ≤
        4*(N^(-5+2*q))^(α/2) := hYMove.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hVar hp.le) (by norm_num))
    have hYY : ‖Y i-fixedPoint α z‖ ≤ r := by
      have h0 := hYPrev i
      have heq : Y i-fixedPoint α z =
          (Y i-bulkDiagonalPowerMean p law i E η₀ (α/2))+
          ((bulkDiagonalPowerMean p law i E η₀ (α/2)-fixedPoint α z₀)+
            (fixedPoint α z₀-fixedPoint α z)) := by abel
      have hMove : ‖fixedPoint α z₀-fixedPoint α z‖ ≤ r/2 := by
        rw [norm_sub_rev]
        exact hMoveY.le
      rw [heq]
      have h := (norm_add_le _ _).trans (add_le_add hYMove'
        ((norm_add_le _ _).trans (add_le_add h0 hMove)))
      exact h.trans (by linarith only [hRadiusRate])
    have hYsec := sector_bulkDiagonalPowerMean p law i E η (α/2) hη hp hp₁
    have hRes := hApprox i E η hη hFloor hTop hLamSmall
      (by simpa only [z,mul_comm Complex.I] using hzWays.1)
    have hResY : ‖Y i-phi α z (Y i)‖ ≤ b*N^(-κ) := by simpa only [z,mul_comm Complex.I] using hRes.1
    have hResX : ‖X i-psi α z (Y i)‖ ≤ b*N^(-κ) := by simpa only [z,mul_comm Complex.I] using hRes.2
    refine (hStable z (X i) (Y i) (hz ▸ hη) hzWays.1 hzWays.2 hYsec hYY).trans ?_
    calc
      _ ≤ A*(b*N^(-κ)+b*N^(-κ)) := mul_le_mul_of_nonneg_left (add_le_add hResY hResX) hA.le
      _ = _ := by dsimp [b]; field_simp; ring
  have hYAll (i : Fin n) : ‖Y i-fixedPoint α z‖ ≤ N^(-κ) := by
    nlinarith only [hXY i,norm_nonneg (Complex.I*X i-stieltjes α z),Real.rpow_nonneg hN₀.le (-κ)]
  let j : Fin n := ⟨0,hn⟩
  have hMeanX : Complex.I*X j = ∫ x, traceResolvent x E η ∂μ := by
    rw [show X j = _ from bulkDiagonalPowerMean_one_eq_rotatedTraceMean p law j E η hη]
    rw [← mul_assoc, show Complex.I*(-Complex.I) = 1 by
      rw [mul_neg, ← pow_two, Complex.I_sq, neg_neg], one_mul]
  have hTraceMean : ‖(∫ x, traceResolvent x E η ∂μ)-stieltjes α z‖ ≤ (1/2)*N^(-κ) := by
    have h := hXY j
    rw [hMeanX] at h
    linarith only [h,norm_nonneg (Y j-fixedPoint α z)]
  let badT : Set (UpperEntries n) :=
    {x | 4*Real.log n/(Real.sqrt n*η) <
      ‖traceResolvent x E η-∫ y, traceResolvent y E η ∂μ‖}
  let badD : Set (UpperEntries n) := {x | ∃ i, ℓ⁻¹ < ‖diagonalResolvent x i E η‖}
  have hPrT : μ.real badT ≤ 4*Real.exp (-(Real.log n)^2) :=
    measureReal_removedLaw_traceDeviation_le p law hn E η hη
  have hPrD : μ.real badD ≤ CLam*Real.exp (-(Real.log n)^2/CLam) :=
    (measureReal_bulkDiagonalFailure_le_lambda p law E η ℓ hη
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog) _)).trans hLam
  have hSet : (bulkPointGood p law E η κ)ᶜ \ (bulkPointGood p law E η₀ κ)ᶜ ⊆ badT ∪ badD := by
    intro x hx
    by_contra hx'
    have hTx : x ∉ badT := fun h => hx' (Or.inl h)
    have hDx : x ∉ badD := fun h => hx' (Or.inr h)
    have hT : ‖traceResolvent x E η-stieltjes α z‖ ≤ N^(-κ) := by
      have hObs : ‖traceResolvent x E η-∫ y, traceResolvent y E η ∂μ‖ ≤ (1/2)*N^(-κ) :=
        (le_of_not_gt hTx).trans (hDev η hη hFloor)
      have hNormT := norm_add_le (traceResolvent x E η-∫ y, traceResolvent y E η ∂μ)
        ((∫ y, traceResolvent y E η ∂μ)-stieltjes α z)
      rw [sub_add_sub_cancel] at hNormT
      linarith only [hNormT,hObs,hTraceMean]
    have hDiag (i : Fin n) : ‖diagonalResolvent x i E η‖ ≤ (Real.log n)^(30/(α-1)) := by
      have h : ‖diagonalResolvent x i E η‖ ≤ ℓ⁻¹ := le_of_not_gt fun hi => hDx ⟨i,hi⟩
      have heq : ℓ⁻¹ = (Real.log n)^(30/(α-1)) := by
        change ((Real.log n)^(-30/(α-1)))⁻¹ = _
        rw [show (-30 : ℝ)/(α-1) = -(30/(α-1)) by ring,
          Real.rpow_neg (show 0 ≤ Real.log (n : ℝ) from zero_le_one.trans hlog), inv_inv]
      exact h.trans_eq heq
    exact hx.1 ⟨hT,hDiag,hYAll⟩
  calc
    _ ≤ μ.real badT+μ.real badD := (measureReal_mono hSet).trans (measureReal_union_le _ _)
    _ ≤ 4*Real.exp (-(Real.log n)^2)+CLam*Real.exp (-(Real.log n)^2/CLam) := add_le_add hPrT hPrD
    _ ≤ C*Real.exp (-(Real.log n)^2/C) := by
      have hE₁ : Real.exp (-(Real.log n)^2) ≤ Real.exp (-(Real.log n)^2/C) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div,neg_le_neg_iff]
        exact div_le_self (sq_nonneg _) hC₁
      have hE₂ : Real.exp (-(Real.log n)^2/CLam) ≤ Real.exp (-(Real.log n)^2/C) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div,neg_div,neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hCLam hCC
      rw [add_comm CLam 4] at hCsum
      calc
        _ ≤ 4*Real.exp (-(Real.log n)^2/C)+CLam*Real.exp (-(Real.log n)^2/C) :=
          add_le_add (mul_le_mul_of_nonneg_left hE₁ (by norm_num)) (mul_le_mul_of_nonneg_left hE₂ hCLam.le)
        _ = (4+CLam)*Real.exp (-(Real.log n)^2/C) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCsum (Real.exp_nonneg _)

end LevyProbe
