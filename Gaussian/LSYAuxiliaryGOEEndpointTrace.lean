module

public import Gaussian.DysonPaddedGOEReferenceLaw
public import Gaussian.DysonPaddedNativeEndpointTrace
public import Gaussian.DysonPaddedPublishedTraceTransfer
public import Gaussian.DysonPaddedTraceBudgets

/-! Both actual auxiliary endpoints retain the symmetric real trace after padding. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- At each physical time, each selected native GOE endpoint has the exact
additive-time marginal. Its final stationary normalization is a separate
deterministic energy scaling. -/
theorem DysonPaddedPairWindow.hasLaw_auxiliary_nativeScaledGOEEndpoint {n : ℕ}
    {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q]
    {T : ℝ≥0} {center : Bool → Fin (n+1)} {outer gap : ℝ}
    (R : DysonPaddedPairWindow ((goe (n+1)).prod (goe (n+1))) Q T center outer gap dysonPaddedMatrixStarts)
    (b : Bool) (t : Icc (0:ℝ) (T:ℝ)) :
    HasLaw (fun w => R.nativePath b w t)
      (((goe (n+1)).map ascendingGOEEigenvalue).map (fun d => dysonOUScale t.val • d))
      (((goe (n+1)).prod (goe (n+1))).prod Q) := by
  let P := (goe (n+1)).prod (goe (n+1))
  let μ := P.prod Q
  let Ω := UpperEntries (n+1) × UpperEntries (n+1)
  have hP : MeasurePreserving (Prod.fst : Ω × DysonPaddedBrownianSamples n → Ω) μ P := measurePreserving_fst
  have h₀ : MeasurePreserving (Prod.snd : Ω → UpperEntries (n+1)) P (goe (n+1)) := measurePreserving_snd
  have h₁ : MeasurePreserving (Prod.fst : Ω → UpperEntries (n+1)) P (goe (n+1)) := measurePreserving_fst
  have he := hasLaw_map (P := goe (n+1)) (continuous_ascendingGOEEigenvalues (n+1)).measurable.aemeasurable
  have hStart : μ.map (fun w => dysonPaddedMatrixStarts b w.1) = (goe (n+1)).map ascendingGOEEigenvalue := by
    cases b
    · exact ((he.comp h₀.hasLaw).comp hP.hasLaw).map_eq
    · exact ((he.comp h₁.hasLaw).comp hP.hasLaw).map_eq
  have h := (R.native_selection b).hasLaw_matrix_endpoint (goe (n+1)) hStart t
  rwa [gaussianMixture_goe_ascending_eq_scaled (n+1) t.property.1] at h

set_option maxHeartbeats 700000 in
/-- The original two independent GOE spectra, and the same selected full
Dyson interpolation, have the real trace bound at both normalized
endpoints. Only the compact unit height interval is needed for the
source center comparison. -/
theorem eventually_measureReal_lsy_auxiliaryGOE_normalizedCenterTrace {e D : ℝ}
    (he : 0 < e) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let P := (goe (n+1)).prod (goe (n+1))
      let Ω := UpperEntries (n+1) × UpperEntries (n+1)
      ∀ {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q]
      {center : Bool → Fin (n+1)}
      (R : DysonPaddedPairWindow P Q 1 center (2*N^(205:ℝ)) (N^5) dysonPaddedMatrixStarts)
      {T : ℝ}, 0 ≤ T → T ≤ 1/2 →
      (P.prod Q).real {w : Ω × DysonPaddedBrownianSamples n |
        ∃ b : Bool, ∃ s ∈ Icc (0:ℝ) (κ*T), ∃ η ∈ Icc M⁻¹ 1,
          5*M^e/(M*η) < |(stieltjesVector (R.normalizedTraceTrack (fun _ => 0) w
            (dysonPaddedEndpointLabel b).val s) ⟨0,η⟩).re|} ≤ M^(-D) := by
  let D₀ := D+2
  let D₁ := D₀+1
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  filter_upwards [eventually_measureReal_dysonPadded_nativeGOE_centerTrace (D:=D₁) he,
    eventually_measureReal_dysonPaddedPairWindow_normalized_trace_bad_le 2 D₁,
    eventually_dysonPadded_probability_budget hD₀,eventually_ge_atTop (1:ℕ)] with n hNative hGhost hPower hn
  intro N M κ P Ω Q _ center R T hT hT₁
  let A := P.prod Q
  let S := Ω × DysonPaddedBrownianSamples n
  let z (b : Bool) (w : S) (s : ℝ) := R.normalizedTraceTrack (fun _ => 0) w (dysonPaddedEndpointLabel b).val s
  let x (b : Bool) (w : S) := extendDysonWindowPath zero_le_one (R.nativePath b w)
  let badNative (b : Bool) : Set S := {w | ∃ t ∈ Icc (0:ℝ) T, ∃ η ≥ N⁻¹,
    3*N^e/(N*η) < |(stieltjesVector (x b w t) ⟨0,η⟩).re|}
  let badGhost : Set S := {w | ∃ (b : Bool) (t : Icc (0:ℝ) 1) (ζ : ℂ), |ζ.re| ≤ 1 ∧ N⁻¹ ≤ ζ.im ∧
    2*N^(-98:ℝ) < ‖stieltjesVector (R.normalizedPath 0 (dysonPaddedEndpointLabel b) w
      (DysonPaddedPairWindow.normalizedTime n t)) ((κ:ℂ)*ζ)-stieltjesVector (R.nativePath b w t) ζ‖}
  have hN₂ : 2 ≤ N := by unfold N; exact_mod_cast (by omega : 2 ≤ n+1)
  have hM₃ : 3 ≤ M := by unfold M; exact_mod_cast (by omega : 3 ≤ 2*n+1)
  have hN : 0 < N := (by norm_num : (0:ℝ)<2).trans_le hN₂
  have hM : 0 < M := (by norm_num : (0:ℝ)<3).trans_le hM₃
  have hN₁ : 1 ≤ N := (by norm_num : (1:ℝ)≤2).trans hN₂
  have hM₁ : 1 ≤ M := (by norm_num : (1:ℝ)≤3).trans hM₃
  have hNM : N ≤ M := by unfold N M; push_cast; linarith
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  have hInv : κ*N⁻¹ = M⁻¹ := by change (N/M)*N⁻¹ = M⁻¹; field_simp [hN.ne',hM.ne']
  have hRpow (b : Bool) : A.real (badNative b) ≤ M^(-D₀) :=
    (hNative R b T hT hT₁ (R.hasLaw_auxiliary_nativeScaledGOEEndpoint b)).trans hPower
  have hGpow : A.real badGhost ≤ M^(-D₀) := by
    have hLawZero : gaussianFrom (0 : UpperEntries (n+1)) 1 = goe (n+1) := by
      change (goe (n+1)).map (fun ξ : UpperEntries (n+1) => 0+Real.sqrt 1 • ξ) = goe (n+1)
      simp
    have hAt := hGhost (0 : UpperEntries (n+1)) 1 le_rfl center (Q:=Q)
    rw [hLawZero,show max ((2:ℝ)+3) 5+200=205 by norm_num] at hAt
    exact (hAt R (by rw [norm_zero]; positivity)).trans hPower
  have hGhostSmall : N^(-98:ℝ) ≤ M⁻¹ := by
    have hM₂ : M ≤ N^2 := by unfold M N; push_cast; nlinarith only [sq_nonneg (n:ℝ)]
    have hP : M ≤ N^(98:ℝ) := hM₂.trans (by rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num))
    rw [Real.rpow_neg hN.le]
    exact inv_anti₀ hM hP
  refine ((measureReal_mono (s₂:=badGhost ∪ (badNative false ∪ badNative true)) ?_).trans
    (measureReal_union_le _ _)).trans ((add_le_add hGpow ((measureReal_union_le _ _).trans
      (add_le_add (hRpow false) (hRpow true)))).trans ?_)
  · rintro w ⟨b,s,hs,η,hη,hBad⟩
    by_contra hNo
    have hNoG : w ∉ badGhost := fun hw => hNo (Or.inl hw)
    have hNoN : w ∉ badNative b := by
      cases b
      · exact fun hw => hNo (Or.inr (Or.inl hw))
      · exact fun hw => hNo (Or.inr (Or.inr hw))
    let t := s/κ
    have ht : t ∈ Icc (0:ℝ) T := ⟨div_nonneg hs.1 hκ.le,
      (div_le_iff₀ hκ).mpr (by simpa only [mul_comm] using hs.2)⟩
    let tt : Icc (0:ℝ) 1 := ⟨t,ht.1,ht.2.trans (hT₁.trans (by norm_num))⟩
    let ζ : ℂ := ⟨0,η/κ⟩
    have hη₀ : 0 < η := (inv_pos.mpr hM).trans_le hη.1
    have hηn : N⁻¹ ≤ η/κ := (le_div_iff₀ hκ).mpr (by rw [mul_comm N⁻¹ κ,hInv]; exact hη.1)
    have hZre : |ζ.re| ≤ 1 := by change |(0:ℝ)| ≤ 1; norm_num
    have hZ : (κ:ℂ)*ζ = ⟨0,η⟩ := by
      apply Complex.ext
      · rw [Complex.re_ofReal_mul]; change κ*0=0; ring
      · rw [Complex.im_ofReal_mul]; change κ*(η/κ) = η; field_simp
    have hTime : dysonPaddedEnergyScale n*tt.val = s := by change κ*(s/κ) = s; field_simp
    have hZtrack := R.normalizedTraceTrack_at_physicalTime w (dysonPaddedEndpointLabel b) tt
    rw [hTime] at hZtrack
    have hGp : ‖stieltjesVector (z b w s) ⟨0,η⟩-stieltjesVector (R.nativePath b w tt) ζ‖ ≤ 2*N^(-98:ℝ) := by
      have h := le_of_not_gt fun h => hNoG ⟨b,tt,ζ,hZre,hηn,h⟩
      rw [hZ,← hZtrack] at h
      exact h
    have hxEq : x b w t = R.nativePath b w tt := extendDysonWindowPath_of_mem zero_le_one _ tt.property
    have hNative : |(stieltjesVector (R.nativePath b w tt) ζ).re| ≤ 3*N^e/(N*(η/κ)) := by
      rw [← hxEq]
      exact le_of_not_gt fun h => hNoN ⟨t,ht,η/κ,hηn,h⟩
    have hDen : N*(η/κ) = M*η := by change N*(η/(N/M)) = M*η; field_simp [hN.ne',hM.ne']
    rw [hDen] at hNative
    have hReal := (Complex.abs_re_le_norm _).trans hGp
    rw [Complex.sub_re] at hReal
    have hNative' : |(stieltjesVector (R.nativePath b w tt) ζ).re| ≤ 3*M^e/(M*η) := hNative.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN.le hNM he.le) (by norm_num)) (by positivity))
    have hGhost' : 2*N^(-98:ℝ) ≤ 2*M^e/(M*η) := by
      refine (mul_le_mul_of_nonneg_left hGhostSmall (by norm_num)).trans ?_
      rw [← div_eq_mul_inv]
      refine (div_le_div_of_nonneg_left (by norm_num) (mul_pos hM hη₀)
        (mul_le_of_le_one_right hM.le hη.2)).trans ?_
      have hTwo : (2:ℝ) ≤ 2*M^e := by
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left (Real.one_le_rpow hM₁ he.le) (by norm_num : (0:ℝ)≤2))
      exact div_le_div_of_nonneg_right hTwo (by positivity)
    have hTri := (abs_sub_le ((stieltjesVector (z b w s) ⟨0,η⟩).re)
      ((stieltjesVector (R.nativePath b w tt) ζ).re) 0).trans
      (add_le_add (hReal.trans hGhost') (by simpa only [sub_zero] using hNative'))
    rw [sub_zero] at hTri
    exact (not_lt_of_ge (hTri.trans_eq (by ring))) hBad
  · have hE : M^(-D₀) = M^(-D)/M^2 := by
      unfold D₀
      rw [show -(D+2) = -D-2 by ring,Real.rpow_sub hM,Real.rpow_two]
    rw [hE,← add_div,← add_div,div_le_iff₀ (sq_pos_of_pos hM)]
    have hP := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) hM₃ 2
    have hThree : (3:ℝ) ≤ M^2 := (by norm_num : (3:ℝ) ≤ 3^2).trans hP
    have hPow := mul_le_mul_of_nonneg_right hThree (Real.rpow_nonneg hM.le (-D))
    exact (show M^(-D)+(M^(-D)+M^(-D)) = 3*M^(-D) by ring).le.trans
      (hPow.trans_eq (mul_comm _ _))

end LevyProbe
