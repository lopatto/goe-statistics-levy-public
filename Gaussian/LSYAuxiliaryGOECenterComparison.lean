module

public import Gaussian.LSYAuxiliaryGOECenterScale
public import Gaussian.LSYAuxiliaryGOEEndpointTrace
public import Gaussian.CanonicalMixedBulkComplexTrace
public import Gaussian.InterpolationCenterZeroComparison
public import Gaussian.CanonicalMixedInnerAnchorData

/-! The two actual auxiliary free centers both stay near the symmetric origin.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- A canonical center based on a symmetric physical trace has the
linear-in-time error determined by the real center trace at one height. -/
theorem abs_lsy_auxiliaryGOE_center_of_symmetric_trace
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {r T t₀ c H b V B ρ₀ η A : ℝ}
    (hWindow : CanonicalMixedBulkWindow μ 0 r T t₀ c H b V B ρ₀)
    (hr : 0 < r) (hT : 0 ≤ T) (ht₀ : 0 < t₀) (hc : 0 < c) (hB : 0 ≤ B)
    (hη : 0 < η) (hA : 0 ≤ A) (hSmall : (2*(B/t₀))*T ≤ 1/2)
    {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Icc (0:ℝ) T)) (hγ₀ : γ 0 = 0)
    (hLoc : ∀ t ∈ Icc (0:ℝ) T, γ t ∈ Ioo (-r) r)
    (hDer : ∀ t ∈ Ioo (0:ℝ) T,
      HasDerivAt γ (-(freeSpectralMeasureStieltjes μ t (γ t:ℂ)).re) t)
    (empirical : ℝ → ℂ)
    (hTrace : ∀ t ∈ Ioo (0:ℝ) T,
      ‖freeSpectralMeasureStieltjes μ t ⟨0,η⟩-empirical t‖ ≤ A/η ∧ |(empirical t).re| ≤ A/η) :
    ∀ t ∈ Icc (0:ℝ) T, |γ t| ≤ 2*T*(2*A/η+(2*(B/t₀))*η) := by
  have hK : 0 ≤ 2*(B/t₀) := by positivity
  have hSmall' : T*(B/t₀) ≤ 1/2 := by
    nlinarith only [hSmall,mul_nonneg hT (div_nonneg hB ht₀.le)]
  apply abs_interpolationCenter_le_of_symmetric_trace hT hK hA hη hSmall hγ hγ₀
    (fun t => freeSpectralMeasureStieltjes μ t (γ t:ℂ))
    (fun t => freeSpectralMeasureStieltjes μ t ⟨0,η⟩) empirical hDer hTrace
  intro t ht
  have hγloc := hLoc t (Ioo_subset_Icc_self ht)
  have hZ₀ : (⟨0,η⟩:ℂ).re ∈ Ioo ((0:ℝ)-2*r) ((0:ℝ)+2*r) := by
    change (0:ℝ) ∈ Ioo (0-2*r) (0+2*r)
    exact ⟨by linarith only [hr],by linarith only [hr]⟩
  have hZ₁ : ((γ t:ℝ):ℂ).re ∈ Ioo ((0:ℝ)-2*r) ((0:ℝ)+2*r) := by
    change γ t ∈ Ioo (0-2*r) (0+2*r)
    exact ⟨by linarith only [hγloc.1,hr],by linarith only [hγloc.2,hr]⟩
  refine (hWindow.norm_trace_sub_le hc ht₀ hB hSmall' (Ioo_subset_Ioc_self ht) hZ₀ hZ₁ hη.le
    (by simp)).trans (mul_le_mul_of_nonneg_left ?_ hK)
  have hNorm : ‖(⟨0,η⟩:ℂ)‖ = η := by
    have hEq : (⟨0,η⟩:ℂ) = (η:ℂ)*Complex.I := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rw [hEq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη]
  exact (norm_sub_le ((γ t:ℝ):ℂ) ⟨0,η⟩).trans_eq (by
    rw [hNorm,Complex.norm_real,Real.norm_eq_abs,add_comm])

/-- The measured center's canonical rank identity and inner-anchor velocity
supply the physical trajectory required for the symmetric center estimate. -/
theorem canonicalMixedBulkWindow_centerTrajectory
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {r T t₀ c H b U B ρ₀ rank : ℝ}
    (hWindow : CanonicalMixedBulkWindow μ 0 r T t₀ c H b U B ρ₀)
    (hAnchor : CanonicalMixedInnerAnchorData μ 0 r T rank 0) (hMass : μ.real (Iic 0) = rank) :
    let γ (t : ℝ) := classicalSpectralLocation (fun x => (freeSpectralMeasureLaw μ t).real (Iic x)) rank
    ContinuousOn γ (Icc (0:ℝ) T) ∧ γ 0 = 0 ∧
      (∀ t ∈ Icc (0:ℝ) T, γ t ∈ Ioo (-r) r) ∧
      ∀ t ∈ Ioo (0:ℝ) T,
        HasDerivAt γ (-(freeSpectralMeasureStieltjes μ t (γ t:ℂ)).re) t := by
  intro γ
  obtain ⟨hγ,v,_,hV,hD⟩ := hAnchor.velocity
  refine ⟨hγ,hAnchor.start,?_,?_⟩
  · intro t ht
    change classicalSpectralLocation (fun x => (freeSpectralMeasureLaw μ t).real (Iic x)) rank ∈ Ioo (-r) r
    rw [← hMass]
    simpa only [zero_sub,zero_add] using (hWindow.classical.2 t ht).1
  · intro t ht
    have hDer := (hD t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    rw [hV t ⟨ht.1,ht.2.le⟩] at hDer
    exact hDer

set_option maxHeartbeats 1000000 in
/-- Both canonical centers of one already selected auxiliary GOE pair
satisfy the source A.9 power bound. This uses its own A.7 event and the
original native real-trace estimate, with the actual ghost splice. -/
theorem eventually_measureReal_lsy_auxiliaryGOE_centerComparison
    {e D σ ω₀ ω₁ B W : ℝ} (he : 0 < e) (hD : 0 ≤ D) (hσ : 0 < σ) (hσe : σ ≤ e)
    (hσω : σ < ω₀/2) (hω : ω₁ < ω₀) (hB : 0 ≤ B) (hW : 0 ≤ W) (kHeight : ℕ) :
    let C := 36*(2*max W 5+2*B)
    ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let P := (goe (n+1)).prod (goe (n+1))
      let Ω := UpperEntries (n+1) × UpperEntries (n+1)
      ∀ {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q]
      {center : Bool → Fin (n+1)}
      (R : DysonPaddedPairWindow P Q 1 center (2*N^(205:ℝ)) (N^5) dysonPaddedMatrixStarts)
      {T t₀ r c H b V ρ₀ : ℝ},
      0 ≤ T → T ≤ 1/2 → (1/2)*M^(ω₀-1) ≤ t₀ → t₀ ≤ 1 → κ*T ≤ 9*M^(ω₁-1) →
      0 < r → 0 < c →
      ∀ (good : Set (Ω × DysonPaddedBrownianSamples n))
        (μ : (Ω × DysonPaddedBrownianSamples n) → Bool → Measure ℝ)
        (γ : (Ω × DysonPaddedBrownianSamples n) → Bool → ℝ → ℝ),
      let S := κ*T
      (∀ w ∈ good, ∀ a : Bool, ∃ hProb : IsProbabilityMeasure (μ w a), let _ := hProb
        CanonicalMixedBulkWindow (μ w a) 0 r S t₀ c H b V B ρ₀ ∧
        ContinuousOn (γ w a) (Icc 0 S) ∧ γ w a 0 = 0 ∧
        (∀ s ∈ Icc 0 S, γ w a s ∈ Ioo (-r) r) ∧
        (∀ s ∈ Ioo 0 S, HasDerivAt (γ w a) (-(freeSpectralMeasureStieltjes (μ w a) s (γ w a s:ℂ)).re) s) ∧
        ∀ s ∈ Icc 0 S, ∀ η ∈ Icc (M^(σ-1)) (M^kHeight),
          ‖stieltjesVector (R.normalizedTraceTrack (fun _ => 0) w (dysonPaddedEndpointLabel a).val s) ⟨0,η⟩-
            freeSpectralMeasureStieltjes (μ w a) s ⟨0,η⟩‖ ≤ W*M^σ/(M*η)) →
      (P.prod Q).real {w | w ∈ good ∧ ∃ a : Bool, ∃ s ∈ Icc 0 S,
        C*M^(e+ω₁-1-ω₀/2) < |γ w a s|} ≤ M^(-D) := by
  intro C
  have hCast : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    omega
  filter_upwards [eventually_measureReal_lsy_auxiliaryGOE_normalizedCenterTrace he hD,
    eventually_lsy_auxiliaryGOE_center_height hσ hσω kHeight,
    hCast.eventually (eventually_shortRangeConstant_le_nat_rpow (72*B) (sub_pos.mpr hω))]
    with n hGOE hHeight hLarge
  intro N M κ P Ω Q _ center R T t₀ r c H b V ρ₀ hT hT₁ hLow hTop hUpper hr hc good μ γ S hData
  have hM : 0 < M := by unfold M; positivity
  have hM₁ : 1 ≤ M := by unfold M; exact_mod_cast (by omega : 1 ≤ 2*n+1)
  have hS : 0 ≤ S := mul_nonneg (dysonPaddedEnergyScale_pos n).le hT
  have ht₀ := (mul_pos (by norm_num : 0 < (1/2:ℝ)) (Real.rpow_pos_of_pos hM (ω₀-1))).trans_le hLow
  let η := Real.sqrt (t₀/M)
  have hη : 0 < η := Real.sqrt_pos.mpr (div_pos ht₀ hM)
  have hηRange : η ∈ Icc (M^(σ-1)) (M^kHeight) := (hHeight t₀ hLow hTop).1
  have hηNative : η ∈ Icc M⁻¹ 1 := by
    refine ⟨?_,?_⟩
    · rw [← Real.rpow_neg_one]
      exact (Real.rpow_le_rpow_of_exponent_le hM₁ (by linarith only [hσ])).trans hηRange.1
    · unfold η
      rw [Real.sqrt_le_iff,one_pow]
      exact ⟨zero_le_one,(div_le_one hM).2 (hTop.trans hM₁)⟩
  have hSmall : (2*(B/t₀))*S ≤ 1/2 := by
    have hLarge' : (72*B)*M^(ω₁-1) ≤ M^(ω₀-1) := by
      have h := mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hM.le (ω₁-1))
      rwa [← Real.rpow_add hM,show ω₀-ω₁+(ω₁-1)=ω₀-1 by ring] at h
    rw [show 2*(B/t₀)*S = (2*B*S)/t₀ by ring]
    apply (div_le_iff₀ ht₀).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hUpper (show 0 ≤ 2*B by positivity),hLarge',hLow]
  have hTail := hGOE R hT hT₁
  refine (measureReal_mono ?_).trans hTail
  rintro w ⟨hw,a,s,hs,hBad⟩
  by_contra hFail
  obtain ⟨hProb,hWindow,hγ,hZero,hLoc,hDer,hTrace⟩ := hData w hw a
  let _ := hProb
  let empirical (t : ℝ) : ℂ := stieltjesVector
    (R.normalizedTraceTrack (fun _ => 0) w (dysonPaddedEndpointLabel a).val t) ⟨0,η⟩
  let A := (max W 5)*M^e/M
  have hA : 0 ≤ A := div_nonneg (mul_nonneg (hW.trans (le_max_left _ _))
    (Real.rpow_nonneg hM.le _)) hM.le
  have hCut (t : ℝ) (ht : t ∈ Ioo 0 S) :
      ‖freeSpectralMeasureStieltjes (μ w a) t ⟨0,η⟩-empirical t‖ ≤ A/η ∧ |(empirical t).re| ≤ A/η := by
    have hU := hTrace t (Ioo_subset_Icc_self ht) η hηRange
    have hV : |(empirical t).re| ≤ 5*M^e/(M*η) :=
      le_of_not_gt fun h => hFail ⟨a,t,Ioo_subset_Icc_self ht,η,hηNative,h⟩
    constructor
    · rw [norm_sub_rev]
      refine hU.trans ?_
      unfold A
      rw [div_div]
      exact div_le_div_of_nonneg_right (mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow_of_exponent_le hM₁ hσe) (by positivity) (hW.trans (le_max_left _ _))) (by positivity)
    · refine hV.trans ?_
      unfold A
      rw [div_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
  have hMain := abs_lsy_auxiliaryGOE_center_of_symmetric_trace hWindow hr hS ht₀ hc hB hη hA hSmall
    hγ hZero hLoc hDer empirical hCut s hs
  have hBalance := interpolationCenter_cutoff_balance (W:=2*max W 5) (C:=2*B) hM₁ ht₀ (by positivity) he.le
  have hExact : 2*A/η+(2*(B/t₀))*η = ((2*max W 5)*M^e/M)/η+((2*B)/t₀)*η := by unfold A; ring
  rw [hExact] at hMain
  apply (not_lt_of_ge (hMain.trans ?_)) hBad
  calc
    _ ≤ 2*S*((2*max W 5+2*B)*M^e/Real.sqrt (M*t₀)) :=
      mul_le_mul_of_nonneg_left hBalance (by positivity)
    _ = (2*(2*max W 5+2*B))*S*M^e/Real.sqrt (M*t₀) := by ring
    _ ≤ _ := by
      have h := lsy_auxiliaryGOE_center_error_power_le (C:=2*(2*max W 5+2*B)) (e:=e) hM
        (by positivity) hS hLow hUpper
      refine h.trans_eq ?_
      unfold C
      ring

end LevyProbe
