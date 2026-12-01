module

public import Gaussian.LSYMixedInterpolationChartData
public import Gaussian.DysonPaddedNativeChartRanks
public import Gaussian.LSYInterpolationCutoffScale
public import Gaussian.InitialQuantileRankWindow
public import Gaussian.SemicircleDensityDerivatives
public import Gaussian.SemicircleCenterSpacing
public import Gaussian.ClampedMixedQuantilePath
public import Gaussian.NearestClassicalRank

/-! The auxiliary GOE pair has one exact common semicircle label chart. -/

@[expose] public section

noncomputable section

open Filter Set

namespace LevyProbe

set_option maxHeartbeats 500000 in
/-- The two GOE starts have the same centered real classical chart with
the original native rank offset. Its derivative bounds hold at any
positive reference smoothing clock at most one. -/
theorem eventually_lsy_auxiliaryGOE_classicalChart :
    let c := 1/(2*Real.pi)
    let C := 1/Real.pi
    let a := c/(32*C)
    let B₁ := 1/c^3
    let B₂ := (3+C)/c^5
    ∀ᶠ n : ℕ in atTop, ∀ G t₀ : ℝ, 0 < G → G ≤ 1 → ((n+1:ℕ):ℝ)⁻¹ ≤ G^2 →
      0 < t₀ → t₀ ≤ 1 →
      let N := ((n+1:ℕ):ℝ)
      let i₀ : Fin (n+1) := ⟨n/2,by omega⟩
      let p := if Even (n+1) then (1:ℝ) else 1/2
      ∃ k : ℕ, ∃ lo hi : Fin (n+1), ∃ f : ℝ → ℝ,
        lo < i₀ ∧ i₀ < hi ∧ (lo:ℝ) = (i₀:ℝ)-(k:ℝ) ∧ (hi:ℝ) = (i₀:ℝ)+(k:ℝ) ∧
        c*N*G/32 ≤ (k:ℝ) ∧ (k:ℝ) ≤ c*N*G/16 ∧ Continuous f ∧
        (∀ x ∈ Icc (lo:ℝ) (hi:ℝ), |f x| ≤ G/16 ∧ semicircleCumulativeMass (f x) = (x+p)/N) ∧
        f (lo:ℝ) ≤ -(a*G) ∧ a*G ≤ f (hi:ℝ) ∧
        LSYMixedInterpolationChartData lo hi i₀ (fun _ => f) t₀ (1/C) (1/c) B₁ B₂ (semicircleDensity 0) := by
  intro c C a B₁ B₂
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 < C := by unfold C; positivity
  have hc₁ : c ≤ 1/4 := by
    unfold c
    apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).2
    linarith only [Real.pi_gt_three]
  have hNat : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [hNat.eventually (eventually_lsy_symmetricBulkCutoff_budget hc hc₁
    (q:=1/16) (by norm_num) (by norm_num))] with n hBudget
  intro G t₀ hG hG₁ hSq ht₀ ht₁ N i₀ p
  have hn : 0 < n+1 := Nat.succ_pos n
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hP : p ∈ Icc (0:ℝ) 1 := by unfold p; split <;> norm_num
  have hCenterRank : ((i₀:ℝ)+p)/N = 1/2 := by
    change (((n/2:ℕ):ℝ)+p)/N = 1/2
    rw [show n/2 = (n+1-1)/2 by simp]
    exact central_classical_rank_eq_one_half hn
  have hCenterSum : (i₀:ℝ)+p = N/2 := by
    have h := (div_eq_iff hN.ne').1 hCenterRank
    linarith only [h]
  let R := c*N*G/16
  have hR : 2 ≤ R := by
    have h := (hBudget G hG hG₁ hSq).2
    change 4 ≤ c*N*(1/16*G) at h
    unfold R
    linarith only [h]
  have hRoom : 2*R ≤ N/2 := by
    have h := mul_le_mul hc₁ hG₁ hG.le (by norm_num : (0:ℝ) ≤ 1/4)
    have h' := mul_le_mul_of_nonneg_right h hN.le
    unfold R
    nlinarith only [h',hN]
  obtain ⟨k,lo',hi',hk,hK,hCuts,_,_⟩ := exists_dysonPaddedNativeChartRanks
    (fun _ => i₀) hP.1 hP.2 hR (fun _ => ⟨by linarith only [hCenterSum,hRoom],by linarith only [hCenterSum,hRoom]⟩)
  let lo := lo' false
  let hi := hi' false
  obtain ⟨hLo,hHi,hLoEq,hHiEq⟩ := hCuts false
  have hLoR : (lo:ℝ) < i₀ := by exact_mod_cast hLo
  have hHiR : (i₀:ℝ) < hi := by exact_mod_cast hHi
  have hLH : (lo:ℝ) ≤ hi := hLoR.le.trans hHiR.le
  have hCenter : (i₀:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ) := ⟨hLoR,hHiR⟩
  let F := semicircleCumulativeMass
  let X := classicalSpectralLabel F N p
  let J := Ioo ((i₀:ℝ)-N*(c*(G/8))) ((i₀:ℝ)+N*(c*(G/8)))
  have hF0 : F 0 = ((i₀:ℝ)+p)/N := by
    change semicircleCumulativeMass 0 = ((i₀:ℝ)+p)/N
    rw [hCenterRank,semicircleCumulativeMass_zero]
  have hSmall (x : ℝ) (hx : x ∈ Icc (lo:ℝ) (hi:ℝ)) : |x-(i₀:ℝ)| ≤ (k:ℝ) := by
    have hL := hx.1
    have hH := hx.2
    change (lo:ℝ) ≤ x at hL
    change x ≤ (hi:ℝ) at hH
    rw [hLoEq] at hL
    rw [hHiEq] at hH
    exact abs_le.mpr ⟨by linarith only [hL],by linarith only [hH]⟩
  have hJ : Icc (lo:ℝ) (hi:ℝ) ⊆ J := by
    intro x hx
    have hX := hSmall x hx
    have hK' : (k:ℝ) < N*(c*(G/8)) := by
      unfold R at hK
      nlinarith only [hK,show 0 < c*N*G by positivity]
    have h := abs_lt.mp (hX.trans_lt hK')
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have hQ (x : ℝ) (hx : x ∈ J) :
      X x ∈ Ioo (-(G/8)) (G/8) ∧ F (X x) = (x+p)/N ∧ |X x| ≤ |x-(i₀:ℝ)|/(N*c) := by
    have hLocal : |x-(i₀:ℝ)| < N*(c*(G/8)) := abs_lt.mpr
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have h := classicalSpectralLabel_mem_of_center_density_floor continuous_semicircleCumulativeMass
      monotone_semicircleCumulativeMass hN (show 0 < G/8 by positivity) hc hF0
      (fun E _ => hasDerivAt_semicircleCumulativeMass E)
      (fun E hE => semicircleDensity_lower_of_abs_le_one (abs_le.mpr
        ⟨by linarith only [hE.1,hG₁],by linarith only [hE.2,hG₁]⟩)) hLocal
    simpa only [zero_sub,zero_add,sub_zero] using h
  have hQ' (x : ℝ) (hx : x ∈ J) : X x ∈ Ioo (-1:ℝ) 1 := by
    have hs := (hQ x hx).1
    exact ⟨by linarith only [hs.1,hG₁],by linarith only [hs.2,hG₁]⟩
  have hStrict : StrictMonoOn F (Ioo (-1:ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) continuous_semicircleCumulativeMass.continuousOn ?_
    intro E hE
    rw [interior_Ioo] at hE
    change 0 < deriv semicircleCumulativeMass E
    rw [(hasDerivAt_semicircleCumulativeMass E).deriv]
    exact hc.trans_le (semicircleDensity_lower_of_abs_le_one (abs_le.mpr ⟨hE.1.le,hE.2.le⟩))
  have hBounds (E : ℝ) (hE : E ∈ Ioo (-1:ℝ) 1) :
      semicircleDensity E ∈ Icc c C ∧ DifferentiableAt ℝ semicircleDensity E ∧
        DifferentiableAt ℝ (deriv semicircleDensity) E ∧
        |deriv semicircleDensity E| ≤ 1/t₀ ∧ |deriv (deriv semicircleDensity) E| ≤ 1/t₀^2 := by
    obtain ⟨hL,hU,hD,hD₂,hD₁B,hD₂B⟩ := semicircleDensity_derivative_bounds_unit
      (abs_le.mpr ⟨hE.1.le,hE.2.le⟩)
    have ht₂ : t₀^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ht₀.le ht₁ 2
    exact ⟨⟨hL,hU⟩,hD,hD₂,hD₁B.trans ((le_div_iff₀ ht₀).mpr (by simpa only [one_mul])),
      hD₂B.trans ((le_div_iff₀ (sq_pos_of_pos ht₀)).mpr (by simpa only [one_mul]))⟩
  have hD := classicalSpectralLabel_derivative_bounds_of_density continuous_semicircleCumulativeMass
    monotone_semicircleCumulativeMass hStrict hN ht₀ hc (fun E _ => hasDerivAt_semicircleCumulativeMass E)
    hBounds (isOpen_Ioo : IsOpen J) (fun x hx => ⟨hQ' x hx,(hQ x hx).2.1⟩)
  have hNormL : 1/(N*C) = (1/C)/N := by rw [div_div,mul_comm C]
  have hNormU : 1/(N*c) = (1/c)/N := by rw [div_div,mul_comm c]
  have hD' (x : ℝ) (hx : x ∈ J) : DifferentiableAt ℝ X x ∧
      DifferentiableAt ℝ (deriv X) x ∧ DifferentiableAt ℝ (deriv (deriv X)) x ∧
      deriv X x ∈ Icc ((1/C)/N) ((1/c)/N) ∧
      |deriv (deriv X) x| ≤ B₁/(N^2*t₀) ∧ |deriv (deriv (deriv X)) x| ≤ B₂/(N^3*t₀^2) := by
    obtain ⟨hX,hX₁,hX₂,hBox,hB₁,hB₂⟩ := hD x hx
    rw [hNormL,hNormU] at hBox
    exact ⟨hX,hX₁,hX₂,hBox,hB₁.trans_eq (by unfold B₁; ring),hB₂.trans_eq (by unfold B₂; ring)⟩
  have hLips := affineSpectralPosition_biLipschitz_of_derivative_bounds (a:=0) le_rfl zero_le_one
    (show 0 < (1/C)/N by positivity) (fun x hx => (hD' x (hJ hx)).1.hasDerivAt)
    (fun x hx => (hD' x (hJ hx)).1.hasDerivAt) (fun x hx => (hD' x (hJ hx)).2.2.2.1)
    (fun x hx => (hD' x (hJ hx)).2.2.2.1)
  have hEq0 : affineSpectralPosition X (fun x => X x-X x) 0 = X := by
    funext x
    simp [affineSpectralPosition]
  simp only [hEq0] at hLips
  let f := clampedCentralLabel (lo:ℝ) (hi:ℝ) hLH X
  obtain ⟨hf,hfEq,hfMono,hfLip,hfDer⟩ := clampedCentralLabel_preserves_chart hLH hLips.1 hLips.2.1
    (fun x hx y hy => (hLips.2.2 x hx y hy).2) (fun x hx => hD' x (hJ (Ioo_subset_Icc_self hx)))
  have hX0 : X i₀ = 0 := by
    have h := (hQ (i₀:ℝ) (hJ (Ioo_subset_Icc_self hCenter))).2.2
    simpa only [sub_self,abs_zero,zero_div,abs_nonpos_iff] using h
  have hf0 : f i₀ = 0 := (hfEq (Ioo_subset_Icc_self hCenter)).trans hX0
  have hD0 : HasDerivAt f ((N*semicircleDensity 0)⁻¹) (i₀:ℝ) := by
    have h := hasDerivAt_classicalSpectralLocation_label continuous_semicircleCumulativeMass
      monotone_semicircleCumulativeMass hStrict (by norm_num : (0:ℝ) ∈ Ioo (-1:ℝ) 1)
      (by rw [semicircleDensity_zero]; positivity : semicircleDensity 0 ≠ 0)
      (hasDerivAt_semicircleCumulativeMass 0) hF0
    apply h.congr_of_eventuallyEq
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hCenter) fun x hx => hfEq (Ioo_subset_Icc_self hx)
  have hFew : ∀ x ∈ Icc (lo:ℝ) (hi:ℝ), |f x| ≤ G/16 ∧ F (f x) = (x+p)/N := by
    intro x hx
    rw [show f x = X x from hfEq hx]
    obtain ⟨_,hRank,hDist⟩ := hQ x (hJ hx)
    refine ⟨hDist.trans ((div_le_div_of_nonneg_right ((hSmall x hx).trans hK) (by positivity)).trans_eq ?_),hRank⟩
    unfold R
    field_simp
  have hLeft : (lo:ℝ) ∈ Icc (lo:ℝ) (hi:ℝ) := left_mem_Icc.mpr hLH
  have hRight : (hi:ℝ) ∈ Icc (lo:ℝ) (hi:ℝ) := right_mem_Icc.mpr hLH
  have hL := (hLips.2.2 (i₀:ℝ) (Ioo_subset_Icc_self hCenter) (lo:ℝ) hLeft).1
  have hU := (hLips.2.2 (hi:ℝ) hRight (i₀:ℝ) (Ioo_subset_Icc_self hCenter)).1
  have hLoF : f (lo:ℝ) ≤ 0 := by
    rw [← hf0]
    exact (hfMono hLeft (Ioo_subset_Icc_self hCenter) hLoR).le
  have hHiF : 0 ≤ f (hi:ℝ) := by
    rw [← hf0]
    exact (hfMono (Ioo_subset_Icc_self hCenter) hRight hHiR).le
  rw [← (show f (lo:ℝ) = X (lo:ℝ) from hfEq hLeft)] at hL
  rw [← (show f (hi:ℝ) = X (hi:ℝ) from hfEq hRight)] at hU
  change (lo:ℝ) = (i₀:ℝ)-(k:ℝ) at hLoEq
  change (hi:ℝ) = (i₀:ℝ)+(k:ℝ) at hHiEq
  rw [hX0,zero_sub,abs_neg,abs_of_nonpos hLoF,
    abs_of_pos (sub_pos.mpr hLoR),hLoEq,sub_sub_cancel] at hL
  rw [hX0,sub_zero,abs_of_nonneg hHiF,
    abs_of_pos (sub_pos.mpr hHiR),hHiEq,add_sub_cancel_left] at hU
  rw [← hLoEq] at hL
  rw [← hHiEq] at hU
  have hMargin : a*G ≤ ((1/C)/N)*(k:ℝ) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hk (by positivity))
    unfold a R
    field_simp <;> norm_num
  refine ⟨k,lo,hi,f,hLo,hHi,hLoEq,hHiEq,?_,hK,hf,hFew,by linarith only [hL,hMargin],hMargin.trans hU,?_⟩
  · unfold R at hk
    linarith only [hk]
  · exact ⟨hf.comp continuous_snd,fun _ _ => ⟨hf0,hD0⟩,fun _ _ => ⟨hfMono,hfLip,hfDer⟩⟩

end LevyProbe
