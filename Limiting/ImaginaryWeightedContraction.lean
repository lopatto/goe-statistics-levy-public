module

public import Limiting.ImaginaryWeightedSmooth
public import Limiting.AngularOperatorCompletion

/-! The quantitative imaginary-height estimate persists on the weighted graph. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

private theorem negI_mul_vertical (η : ℝ) : -Complex.I*((η:ℂ)*Complex.I) = (η:ℂ) := by
  calc
    _ = -(η:ℂ)*(Complex.I*Complex.I) := by ring
    _ = _ := by simp [Complex.I_mul_I]

private theorem angularC1Pair_const_eq {r : ℝ} (hr : 0 < r) (c : ℂ) :
    angularC1Pair hr (show Continuous (fun _ : ℝ => c) from continuous_const)
        (show Continuous (fun _ : ℝ => (0:ℂ)) from continuous_const) =
      (ContinuousMap.const AngularSegment c, (0 : C(AngularSegment,ℂ))) := by
  apply Prod.ext
  · ext x
    rfl
  · ext x
    change ((angularCenterWeight (x:ℝ)^r:ℝ):ℂ) * 0 = 0
    exact mul_zero _

private theorem eq_of_weighted_graph_values {r : ℝ} (hr₁ : r < 1) {F G : AngularProfilePair}
    (hF : F ∈ angularWeightedGraphSpace hr₁) (hG : G ∈ angularWeightedGraphSpace hr₁)
    (hEq : ∀ x : AngularSegment, F.1 x = G.1 x) : F = G := by
  apply AngularProfileCompatible.ext_value ((mem_angularWeightedGraphSpace_iff hr₁ _).1 hF).1
    ((mem_angularWeightedGraphSpace_iff hr₁ _).1 hG).1
  ext x
  exact hEq x

private theorem weighted_profile_eval_sub_norm_le (F G : AngularProfilePair) (x : AngularSegment) :
    ‖F.1 x - G.1 x‖ ≤ ‖F-G‖ :=
  ((F-G).1.norm_coe_le_norm x).trans (le_max_left _ _)

/-- At imaginary height the exact transform contracts against a constant profile
with a coefficient that tends to zero as the height tends to infinity. -/
theorem exists_norm_weightedAngularUpsilon_imaginary_sub_const_le {β r : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1)
    {U : ℂ → AngularProfilePair → AngularProfilePair}
    (hU : IsWeightedAngularUpsilon β hr₁ U)
    (hLip : ∀ ε, UniformPositiveAngularLipschitz hr₁ ε U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {η : ℝ}, 0 < η → ∀ {F : AngularProfilePair},
      F ∈ angularWeightedGraphSpace hr₁ → (∀ x : AngularSegment, 0 < (F.1 x).re) →
      ∀ c : ℂ, 0 < c.re →
        let G : AngularProfilePair := (ContinuousMap.const AngularSegment c,0)
        let z := (η:ℂ)*Complex.I
        ‖U z F-U z G‖ ≤ C * η^(-(β+β)) * ‖F-G‖ := by
  obtain ⟨C,hC,hSmoothBound⟩ := exists_norm_smoothWeightedUpsilonProfile_imaginary_sub_const_le hβ hβ₁ hr hr₁
  refine ⟨C,hC,?_⟩
  intro η hη F hF hPos c hc G z
  have hz : 0 < z.im := by simpa [z,Complex.mul_im] using hη
  have hh : 0 ≤ (η:ℂ).re := by simpa only [Complex.ofReal_re] using hη.le
  have hGc : G = angularC1Pair hr
        (show Continuous (fun _ : ℝ => c) from continuous_const)
        (show Continuous (fun _ : ℝ => (0:ℂ)) from continuous_const) :=
    (angularC1Pair_const_eq hr c).symm
  have hGraph : G ∈ angularWeightedGraphSpace hr₁ := by
    rw [hGc]
    exact angularC1Pair_mem_graph hr hr₁ _ _ (fun x => hasDerivAt_const x c)
  have hSmooth (P : AngularProfilePair) (hP : P ∈ angularC1Pairs hr)
      (hPosP : ∀ x : AngularSegment, 0 < (P.1 x).re) :
      ‖U z P-U z G‖ ≤ C * η^(-(β+β)) * ‖P-G‖ := by
    obtain ⟨H,d,hH,hd,hHd,rfl⟩ := hP
    obtain ⟨a,ha,hFlo⟩ := exists_segment_realFloor (angularC1Pair hr hH hd) hPosP
    let b := min a c.re
    have hb : 0 < b := lt_min ha hc
    have hFloor (x : ℝ) (hx : x ∈ Icc 0 1) : b ≤ (H x).re :=
      (min_le_left _ _).trans (hFlo ⟨x,hx⟩)
    have hCfloor : b ≤ c.re := min_le_right _ _
    let S := smoothWeightedUpsilonProfile hβ hβ₁ hr hb hh hH hd hHd
    let T := smoothWeightedUpsilonProfile hβ hβ₁ hr hb hh continuous_const continuous_const
      (fun x => hasDerivAt_const x c)
    have hPmem := angularC1Pair_mem_graph hr hr₁ hH hd hHd
    obtain ⟨hSP,hSPval⟩ := hU z hz _ hPmem hPosP
    obtain ⟨hTP,hTPval⟩ := hU z hz G hGraph (fun x => hc)
    have hSval (x : AngularSegment) := smoothWeightedUpsilonProfile_value_eq hβ hβ₁ hr hb hz.le
      hH hd hHd hFloor x
    have hTval (x : AngularSegment) := smoothWeightedUpsilonProfile_value_eq hβ hβ₁ hr hb hz.le
      (show Continuous (fun _ : ℝ => c) from continuous_const)
      (show Continuous (fun _ : ℝ => (0:ℂ)) from continuous_const)
      (fun v => hasDerivAt_const v c) (fun _ _ => hCfloor) x
    have hηEq : -Complex.I*z = (η:ℂ) := negI_mul_vertical η
    have hSeq : U z (angularC1Pair hr hH hd) = S := by
      apply eq_of_weighted_graph_values hr₁ hSP
        (smoothWeightedUpsilonProfile_mem_graph hβ hβ₁ hr hr₁ hb hh hH hd hHd)
      intro x
      change angularProfileValueEval x (U z _) = _
      rw [hSPval]
      simpa only [hηEq,S] using (hSval x).symm
    have hTeq : U z G = T := by
      apply eq_of_weighted_graph_values hr₁ hTP
        (smoothWeightedUpsilonProfile_mem_graph hβ hβ₁ hr hr₁ hb hh _ _
          (fun x => hasDerivAt_const x c))
      intro x
      change angularProfileValueEval x (U z G) = _
      rw [hTPval,hGc]
      simpa only [hηEq,T] using (hTval x).symm
    rw [hSeq,hTeq,hGc]
    exact hSmoothBound hb hη hH hd hHd c hFloor hCfloor
  obtain ⟨u,hu,huF⟩ := exists_smoothAngularSeq hr hr₁ hF
  obtain ⟨a,ha,hFloor⟩ := exists_segment_realFloor F hPos
  let b := a/2
  let K := ‖F‖+1
  have hb : 0 < b := half_pos ha
  have hK : 0 < K := by unfold K; positivity
  have huGraph (n : ℕ) : u n ∈ angularWeightedGraphSpace hr₁ := by
    change u n ∈ (angularWeightedGraphSpace hr₁ : Set AngularProfilePair)
    rw [← closure_angularC1Pairs_eq_graph hr hr₁]
    exact subset_closure (hu n)
  have hNormTo := tendsto_iff_norm_sub_tendsto_zero.mp huF
  have hData : ∀ᶠ n : ℕ in atTop, ‖u n‖ ≤ K ∧ ∀ x : AngularSegment, b ≤ ((u n).1 x).re := by
    filter_upwards [hNormTo.eventually_lt_const (show 0 < min b 1 from lt_min hb zero_lt_one)] with n hn
    have hN : ‖u n‖ ≤ K := by
      have h := norm_add_le (u n-F) F
      rw [sub_add_cancel] at h
      unfold K
      linarith [hn.trans_le (min_le_right _ _)]
    refine ⟨hN, fun x => ?_⟩
    have h := (Complex.re_le_norm (F.1 x-(u n).1 x)).trans (weighted_profile_eval_sub_norm_le F (u n) x)
    rw [norm_sub_rev] at h
    simp only [Complex.sub_re] at h
    unfold b at *
    linarith [hFloor x, hn.trans_le (min_le_left _ _)]
  obtain ⟨L,_,hL⟩ := hLip (‖z‖⁻¹) b K hb hK
  have hUTo : Tendsto (fun n => U z (u n)) atTop (𝓝 (U z F)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hSmall : Tendsto (fun n => L*‖u n-F‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hNormTo.const_mul L
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hSmall
    filter_upwards [hData] with n hn
    exact hL z hz (by rw [inv_inv]) (u n) F (huGraph n) hF hn.1 (by unfold K; linarith)
      hn.2 (fun x => (show b ≤ a by unfold b; linarith).trans (hFloor x))
  have hLhs : Tendsto (fun n => ‖U z (u n)-U z G‖) atTop (𝓝 ‖U z F-U z G‖) :=
    (hUTo.sub tendsto_const_nhds).norm
  have hRhs : Tendsto (fun n => (C*η^(-(β+β)))*‖u n-G‖) atTop
      (𝓝 ((C*η^(-(β+β)))*‖F-G‖)) := (huF.sub tendsto_const_nhds).norm.const_mul _
  apply le_of_tendsto_of_tendsto hLhs hRhs
  filter_upwards [hData] with n hn
  exact hSmooth (u n) (hu n) (fun x => hb.trans_le (hn.2 x))

end LevyProbe
