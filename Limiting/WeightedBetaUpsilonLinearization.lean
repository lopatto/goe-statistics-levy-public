module

public import Limiting.WeightedBetaUpsilonFactor

/-! Pass the smooth two-point radial estimate to the exact angular graph operator. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

private theorem exists_norm_weightedBetaGraphUpsilon_smooth_linearization_sub_le {β r a : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1) (ha : 0 < a)
    (hq : a ≤ angularZeroSeedValue β) {U : ℂ → AngularProfilePair → AngularProfilePair}
    (hU : IsWeightedAngularUpsilon β hr₁ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.im → ∀ F J : angularWeightedGraphSpace hr₁,
      F.val ∈ angularC1Pairs hr → J.val ∈ angularC1Pairs hr →
      (∀ x : AngularSegment, a ≤ (F.val.1 x).re) → (∀ x : AngularSegment, a ≤ (J.val.1 x).re) →
      let Ω := weightedBetaGraphConstant hr hr₁ (angularZeroSeedValue β : ℂ)
      let B := weightedBetaGraphOperator hβ hβ₁ hr hr₁
      ‖weightedBetaGraphUpsilon hr₁ U z F - weightedBetaGraphUpsilon hr₁ U z J + B (F - J)‖ ≤
        C * (‖z‖ + ‖F - Ω‖ + ‖J - Ω‖) * ‖F - J‖ := by
  obtain ⟨C,hC,hRad⟩ := exists_norm_smoothAngularRadialProfile_linearization_sub_le hβ hr ha hq
  let c := angularBetaDerivativeCoefficient β
  let B := weightedBetaGraphOperator hβ hβ₁ hr hr₁
  let L := c • B
  have hc : c ≠ 0 := by
    change angularBetaDerivativeCoefficient β ≠ 0
    rw [angularBetaDerivativeCoefficient_seed_sq hβ hβ₁]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (angularZeroSeedValue_pos hβ hβ₁).ne')
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  intro z hz F J hFs hJs hFloorF hFloorJ Ω _
  obtain ⟨F, hF⟩ := F
  obtain ⟨J, hJ⟩ := J
  obtain ⟨H,d,hH,hd,hHd,rfl⟩ := hFs
  obtain ⟨G,e,hG,he,hGe,rfl⟩ := hJs
  let P : angularWeightedGraphSpace hr₁ := ⟨angularC1Pair hr hH hd,hF⟩
  let Q : angularWeightedGraphSpace hr₁ := ⟨angularC1Pair hr hG he,hJ⟩
  let hh := negI_mul_re_nonneg_weightedBeta hz.le
  let R : angularWeightedGraphSpace hr₁ :=
    ⟨smoothAngularRadialProfile hβ hr ha hh hH hd hHd,
      smoothAngularRadialProfile_mem_graph hβ hr hr₁ ha hh hH hd hHd⟩
  let S : angularWeightedGraphSpace hr₁ :=
    ⟨smoothAngularRadialProfile hβ hr ha hh hG he hGe,
      smoothAngularRadialProfile_mem_graph hβ hr hr₁ ha hh hG he hGe⟩
  have hHP (x : ℝ) (hx : x ∈ Icc 0 1) : a ≤ (H x).re := hFloorF ⟨x,hx⟩
  have hGQ (x : ℝ) (hx : x ∈ Icc 0 1) : a ≤ (G x).re := hFloorJ ⟨x,hx⟩
  have hP : weightedBetaGraphUpsilon hr₁ U z P = L R :=
    weightedBetaGraphUpsilon_smooth_factor hβ hβ₁ hr hr₁ ha hU hz hH hd hHd hHP
  have hQ : weightedBetaGraphUpsilon hr₁ U z Q = L S :=
    weightedBetaGraphUpsilon_smooth_factor hβ hβ₁ hr hr₁ ha hU hz hG he hGe hGQ
  have hRem : ‖R - S + c⁻¹ • (P - Q)‖ ≤ C * (‖z‖ + ‖P - Ω‖ + ‖Q - Ω‖) * ‖P - Q‖ := by
    change ‖R.val - S.val + c⁻¹ • (P.val - Q.val)‖ ≤
      C * (‖z‖ + ‖P.val - Ω.val‖ + ‖Q.val - Ω.val‖) * ‖P.val - Q.val‖
    rw [show c = ((angularZeroSeedValue β : ℂ)^2) from angularBetaDerivativeCoefficient_seed_sq hβ hβ₁,
      show Ω.val = (ContinuousMap.const AngularSegment (angularZeroSeedValue β : ℂ),0) from
        weightedBetaGraphConstant_coe hr hr₁ _]
    simpa only [norm_negI_mul_weightedBeta] using hRad hh hH hd hHd hG he hGe hHP hGQ
  change ‖weightedBetaGraphUpsilon hr₁ U z P - weightedBetaGraphUpsilon hr₁ U z Q + B (P - Q)‖ ≤ _
  rw [hP,hQ]
  have hLR : L (c⁻¹ • (P - Q)) = B (P - Q) := by
    change c • B (c⁻¹ • (P - Q)) = B (P - Q)
    rw [map_smul,smul_smul,mul_inv_cancel₀ hc,one_smul]
  rw [← hLR,← map_sub,← map_add]
  exact (L.le_opNorm _).trans (by
    calc
      _ ≤ ‖L‖ * (C * (‖z‖ + ‖P - Ω‖ + ‖Q - Ω‖) * ‖P - Q‖) :=
        mul_le_mul_of_nonneg_left hRem (norm_nonneg _)
      _ = _ := by ring)

private theorem eventually_weightedProfile_near_bounds {r a K : ℝ} {hr₁ : r < 1}
    {F : angularWeightedGraphSpace hr₁} {f : ℕ → angularWeightedGraphSpace hr₁}
    (hf : Tendsto f atTop (𝓝 F)) (ha : 0 < a) (hK : ‖F‖ + 1 ≤ K)
    (hF : ∀ x : AngularSegment, a ≤ (F.val.1 x).re) :
    ∀ᶠ n in atTop, ‖f n‖ ≤ K ∧ ∀ x : AngularSegment, a / 2 ≤ ((f n).val.1 x).re := by
  have hD := Metric.tendsto_nhds.1 hf (min (a / 2) 1) (lt_min (half_pos ha) zero_lt_one)
  filter_upwards [hD] with n hn
  have hNear : ‖f n - F‖ < min (a / 2) 1 := by simpa only [dist_eq_norm] using hn
  have hN := norm_add_le (f n - F) F
  rw [sub_add_cancel] at hN
  refine ⟨hN.trans (by linarith [hNear.trans_le (min_le_right _ _)]),fun x => ?_⟩
  have hR : (F.val.1 x).re - ((f n).val.1 x).re ≤ ‖F - f n‖ := by
    have hVal : ‖(F.val - (f n).val).1 x‖ ≤ ‖F - f n‖ :=
      ((F.val - (f n).val).1.norm_coe_le_norm x).trans (le_max_left _ _)
    exact (Complex.re_le_norm ((F.val - (f n).val).1 x)).trans hVal
  rw [norm_sub_rev] at hR
  linarith [hF x,hNear.trans_le (min_le_left _ _)]

private theorem exists_smoothWeightedGraphSeq {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (F : angularWeightedGraphSpace hr₁) :
    ∃ f : ℕ → angularWeightedGraphSpace hr₁,
      (∀ n, (f n).val ∈ angularC1Pairs hr) ∧ Tendsto f atTop (𝓝 F) := by
  obtain ⟨f, hf, hLim⟩ := exists_smoothAngularSeq hr hr₁ F.property
  have hG (n : ℕ) : f n ∈ angularWeightedGraphSpace hr₁ := by
    change f n ∈ (angularWeightedGraphSpace hr₁ : Set AngularProfilePair)
    rw [← closure_angularC1Pairs_eq_graph hr hr₁]
    exact subset_closure (hf n)
  refine ⟨fun n => ⟨f n,hG n⟩,hf,?_⟩
  exact Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hLim

private theorem tendsto_weightedBetaGraphUpsilon_of_smooth {β r a K : ℝ} {hr₁ : r < 1}
    {U : ℂ → AngularProfilePair → AngularProfilePair} (hU : IsWeightedAngularUpsilon β hr₁ U)
    (hLip : UniformPositiveAngularLipschitz hr₁ 1 U) {z : ℂ} (hz : 0 < z.im) (hZ : ‖z‖ ≤ 1)
    {F : angularWeightedGraphSpace hr₁} {f : ℕ → angularWeightedGraphSpace hr₁}
    (hf : Tendsto f atTop (𝓝 F)) (ha : 0 < a) (hK : ‖F‖ + 1 ≤ K)
    (hF : ∀ x : AngularSegment, a ≤ (F.val.1 x).re) :
    Tendsto (fun n => weightedBetaGraphUpsilon hr₁ U z (f n)) atTop
      (𝓝 (weightedBetaGraphUpsilon hr₁ U z F)) := by
  obtain ⟨L,hL,hBd⟩ := hLip (a/2) K (half_pos ha) (by linarith [norm_nonneg F])
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hL₁ : 0 < L + 1 := by linarith
  have hClose := Metric.tendsto_nhds.1 hf (ε / (L + 1)) (div_pos hε hL₁)
  filter_upwards [eventually_weightedProfile_near_bounds hf ha hK hF,hClose] with n hn hn'
  have hF' (x : AngularSegment) : a / 2 ≤ (F.val.1 x).re := by linarith [hF x]
  rw [dist_eq_norm]
  change ‖(weightedBetaGraphUpsilon hr₁ U z (f n)).val -
      (weightedBetaGraphUpsilon hr₁ U z F).val‖ < ε
  rw [weightedBetaGraphUpsilon_coe hU hz (f n) (fun x => (half_pos ha).trans_le (hn.2 x)),
    weightedBetaGraphUpsilon_coe hU hz F (fun x => ha.trans_le (hF x))]
  have hFK : ‖F.val‖ ≤ K := by rw [Submodule.norm_coe]; linarith
  have hLe := hBd z hz (by simpa only [inv_one] using hZ) (f n).val F.val (f n).property F.property
    hn.1 hFK hn.2 hF'
  have hn'' : ‖(f n).val - F.val‖ < ε / (L + 1) := by
    rw [← Submodule.coe_sub, Submodule.norm_coe]
    simpa only [dist_eq_norm] using hn'
  exact hLe.trans_lt (by
    calc
      _ ≤ (L + 1) * ‖(f n).val - F.val‖ := by gcongr; linarith
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hn'' hL₁
      _ = _ := by field_simp [hL₁.ne'])

/-- On bounded positive spectral parameters the exact angular map has the
two-point linearization at the positive constant seed in the original graph norm. -/
theorem exists_norm_weightedBetaGraphUpsilon_linearization_sub_le {β r a : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1) (ha : 0 < a)
    (hq : a ≤ angularZeroSeedValue β) {U : ℂ → AngularProfilePair → AngularProfilePair}
    (hU : IsWeightedAngularUpsilon β hr₁ U) (hULip : UniformPositiveAngularLipschitz hr₁ 1 U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ 1 →
      ∀ F J : angularWeightedGraphSpace hr₁,
      (∀ x : AngularSegment, a ≤ (F.val.1 x).re) → (∀ x : AngularSegment, a ≤ (J.val.1 x).re) →
      let Ω := weightedBetaGraphConstant hr hr₁ (angularZeroSeedValue β : ℂ)
      let B := weightedBetaGraphOperator hβ hβ₁ hr hr₁
      ‖weightedBetaGraphUpsilon hr₁ U z F - weightedBetaGraphUpsilon hr₁ U z J + B (F - J)‖ ≤
        C * (‖z‖ + ‖F - Ω‖ + ‖J - Ω‖) * ‖F - J‖ := by
  obtain ⟨C,hC,hBound⟩ := exists_norm_weightedBetaGraphUpsilon_smooth_linearization_sub_le
    hβ hβ₁ hr hr₁ (half_pos ha) (show a / 2 ≤ angularZeroSeedValue β by linarith) hU
  refine ⟨C,hC,?_⟩
  intro z hz hZ F J hF hJ Ω B
  obtain ⟨f,hFs,hf⟩ := exists_smoothWeightedGraphSeq hr hr₁ F
  obtain ⟨j,hJs,hj⟩ := exists_smoothWeightedGraphSeq hr hr₁ J
  have hTf := tendsto_weightedBetaGraphUpsilon_of_smooth hU hULip hz hZ hf ha
    (le_refl (‖F‖ + 1)) hF
  have hTj := tendsto_weightedBetaGraphUpsilon_of_smooth hU hULip hz hZ hj ha
    (le_refl (‖J‖ + 1)) hJ
  have hBL := B.continuous.continuousAt.tendsto.comp (hf.sub hj)
  have hLhs := ((hTf.sub hTj).add hBL).norm
  have hΩ : Tendsto (fun _ : ℕ => Ω) atTop (𝓝 Ω) := tendsto_const_nhds
  have hRhs := ((((hf.sub hΩ).norm.const_add ‖z‖).add
    (hj.sub hΩ).norm).const_mul C).mul (hf.sub hj).norm
  apply le_of_tendsto_of_tendsto hLhs hRhs
  filter_upwards [eventually_weightedProfile_near_bounds hf ha (le_refl (‖F‖ + 1)) hF,
    eventually_weightedProfile_near_bounds hj ha (le_refl (‖J‖ + 1)) hJ] with n hnF hnJ
  exact hBound z hz (f n) (j n) (hFs n) (hJs n) hnF.2 hnJ.2

end LevyProbe
