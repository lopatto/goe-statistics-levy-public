module

public import Limiting.AngularEndpointWeightedGraph
public import Limiting.AngularRadialLinearizationPair
public import Limiting.AngularUpsilonValueContinuity
public import Limiting.AngularScalarCalibration

/-! The angular transform at the real endpoint is exactly the scalar fractional transform. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

private def angularRealEndpoint : AngularSegment := ⟨1,zero_le_one,le_rfl⟩

private theorem angularDirection_realEndpoint :
    normalizedAngularDirection (angularRealEndpoint:ℝ) = (1:ℂ) := by
  apply Complex.ext <;> simp [normalizedAngularDirection,angularRealEndpoint]

private theorem angularUpsilonTransform_realEndpoint_of_smooth {β r : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1) {z : ℂ} (hz : 0 ≤ z.im)
    {F : AngularProfilePair} (hF : F ∈ angularC1Pairs hr)
    (hPos : ∀ x : AngularSegment, 0 < (F.1 x).re) :
    angularUpsilonTransform β z (angularProfileHomogeneousExtension β F)
      (normalizedAngularDirection angularRealEndpoint) =
      (Real.Gamma (1-β):ℂ)*scalarMomentTransform β β z (F.1 angularRealEndpoint) := by
  let e := angularRealEndpoint
  let h := -Complex.I*z
  have hh : 0 ≤ h.re := by simpa only [h,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg] using hz
  obtain ⟨a,ha,hFlo⟩ := exists_segment_realFloor F hPos
  obtain ⟨H,d,hH,hd,hD,rfl⟩ := hF
  let F := angularC1Pair hr hH hd
  let R := smoothAngularRadialProfile hβ hr ha hh hH hd hD
  let K := angularNormalizedRadial β h F
  have hGraph : R ∈ angularWeightedGraphSpace hr₁ :=
    smoothAngularRadialProfile_mem_graph hβ hr hr₁ ha hh hH hd hD
  have hFlo' (x : ℝ) (hx : x ∈ Icc 0 1) : a ≤ (H x).re := hFlo ⟨x,hx⟩
  have hR (x : ℝ) (hx : x ∈ Icc 0 1) :
      R.1 (clampAngularSegment x) = angularSmoothRadial β a h H x := by
    rw [show clampAngularSegment x = ⟨x,hx⟩ from clampAngularSegment_coe ⟨x,hx⟩]
    rfl
  have hK : EqOn K (fun x => R.1 (clampAngularSegment x)) (Icc 0 1) := by
    intro x hx
    change K x = R.1 (clampAngularSegment x)
    rw [hR x hx]
    exact (angularSmoothRadial_eq_of_re_ge h F hx rfl (hFlo' x hx)).symm
  change angularUpsilonTransform β z (angularProfileHomogeneousExtension β F)
    (normalizedAngularDirection e) = (Real.Gamma (1-β):ℂ)*scalarMomentTransform β β z (F.1 e)
  rw [angularUpsilonTransform_eq_angularBetaOperator hβ hz F hPos e.property]
  change angularBetaOperator β K 1 = _
  rw [angularBetaOperator_endpoint_right_of_weightedGraph hβ hβ₁ hr hr₁ R hGraph K hK]
  have hK₁ : K 1 = angularRadialLayer β (F.1 e) h := by
    unfold K angularNormalizedRadial
    rw [show clampAngularSegment 1 = e from clampAngularSegment_coe e]
    change angularRadialLayer β (F.1 e) (angularPairing h (normalizedAngularDirection e)) = _
    rw [angularDirection_realEndpoint]
    simp [angularPairing]
  have hAt : K 1 = R.1 e := by
    have h := hK e.property
    change K 1 = R.1 (clampAngularSegment 1) at h
    rwa [show clampAngularSegment 1 = e from clampAngularSegment_coe e] at h
  change ((Real.Gamma (1-β)/(β*Real.Gamma β):ℝ):ℂ)*R.1 e = _
  rw [← hAt,hK₁,angularRadialLayer,scalarMomentTransform,Complex.ofReal_div,Complex.ofReal_mul]
  have hβ₀ : (β:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hΓ : (Real.Gamma β:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hβ).ne'
  change (Real.Gamma (1-β):ℂ)/((β:ℂ)*(Real.Gamma β:ℂ))*
      ((β:ℂ)*dampedMomentIntegral β β h (F.1 e)) =
      (Real.Gamma (1-β):ℂ)*((Real.Gamma β:ℂ)⁻¹*dampedMomentIntegral β β h (F.1 e))
  field_simp [hβ₀,hΓ]

/-- `s1zomegammualpha`: the exact real-endpoint angular transform equals
the manuscript's scalar fractional transform after Gamma normalization. -/
theorem angularUpsilonTransform_realEndpoint {β r : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1) {z : ℂ} (hz : 0 ≤ z.im)
    (F : AngularProfilePair) (hF : F ∈ angularWeightedGraphSpace hr₁)
    (hPos : ∀ x : AngularSegment, 0 < (F.1 x).re) :
    angularUpsilonTransform β z (angularProfileHomogeneousExtension β F) 1 =
      (Real.Gamma (1-β):ℂ)*scalarMomentTransform β β z (F.1 ⟨1,zero_le_one,le_rfl⟩) := by
  let e := angularRealEndpoint
  let h := -Complex.I*z
  have hh : 0 ≤ h.re := by simpa only [h,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg] using hz
  let U (P : AngularProfilePair) := angularUpsilonTransform β z
    (angularProfileHomogeneousExtension β P) (normalizedAngularDirection e)
  let S (P : AngularProfilePair) := (Real.Gamma (1-β):ℂ)*scalarMomentTransform β β z (P.1 e)
  rw [← angularDirection_realEndpoint]
  change U F = S F
  obtain ⟨u,hSmooth,hLim⟩ := exists_smoothAngularSeq hr hr₁ hF
  obtain ⟨a,ha,hFlo⟩ := exists_segment_realFloor F hPos
  let b := a/2
  have hb : 0 < b := half_pos ha
  have hFlo' : ∀ᶠ n : ℕ in atTop, ∀ x : AngularSegment, b ≤ ((u n).1 x).re := by
    have hN := (tendsto_iff_norm_sub_tendsto_zero.mp hLim).eventually_lt_const hb
    filter_upwards [hN] with n hn x
    have hNorm : ‖(F-u n).1 x‖ ≤ ‖u n-F‖ := by
      rw [norm_sub_rev (u n) F]
      exact ((F-u n).1.norm_coe_le_norm x).trans (le_max_left _ _)
    have h := (Complex.re_le_norm ((F-u n).1 x)).trans hNorm
    change (F.1 x).re-((u n).1 x).re ≤ ‖u n-F‖ at h
    unfold b at *
    linarith [hFlo x]
  have hUGraph (n : ℕ) : u n ∈ angularWeightedGraphSpace hr₁ := by
    change u n ∈ (angularWeightedGraphSpace hr₁ : Set AngularProfilePair)
    rw [← closure_angularC1Pairs_eq_graph hr hr₁]
    exact subset_closure (hSmooth n)
  have hDom : ∀ᶠ n : ℕ in atTop, u n ∈ positiveAngularGraph hr₁ :=
    hFlo'.mono fun n hn => ⟨hUGraph n,fun x => hb.trans_le (hn x)⟩
  have hU : Tendsto (fun n => U (u n)) atTop (𝓝 (U F)) :=
    ((continuousOn_angularUpsilonValue hβ hβ₁ hr hr₁ hz e) F ⟨hF,hPos⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hLim,hDom⟩)
  let L (P : AngularProfilePair) : ℂ × ℂ := (h,P.1 e)
  have hL : Continuous L := continuous_const.prodMk (angularProfileValueEval e).continuous
  let A : Set (ℂ × ℂ) := {p | 0 ≤ p.1.re ∧ b ≤ p.2.re}
  have hLF : L F ∈ A := ⟨hh,(show b ≤ a by unfold b; linarith).trans (hFlo e)⟩
  have hLA : ∀ᶠ n : ℕ in atTop, L (u n) ∈ A := hFlo'.mono fun n hn => ⟨hh,hn e⟩
  have hWithin : Tendsto (fun n => L (u n)) atTop (𝓝[A] (L F)) :=
    tendsto_nhdsWithin_iff.2 ⟨hL.continuousAt.tendsto.comp hLim,hLA⟩
  have hM := ((continuousOn_dampedMomentIntegral hβ hβ hb) (L F) hLF).tendsto.comp hWithin
  have hS : Tendsto (fun n => S (u n)) atTop (𝓝 (S F)) :=
    (hM.const_mul (Real.Gamma β:ℂ)⁻¹).const_mul (Real.Gamma (1-β):ℂ)
  have hEq : (fun n => U (u n)) =ᶠ[atTop] (fun n => S (u n)) := hFlo'.mono fun n hn =>
    angularUpsilonTransform_realEndpoint_of_smooth hβ hβ₁ hr hr₁ hz (hSmooth n)
      (fun x => hb.trans_le (hn x))
  exact tendsto_nhds_unique (hU.congr' hEq) hS

/-- `s1zomegammualpha`: every positive weighted angular fixed point whose
endpoint lies in the scalar sector has the correct scalar Stieltjes value. -/
theorem stieltjes_eq_angularScalarMoment_of_weightedFixedPoint {α r : ℝ}
    (hα : α ∈ Ioo 0 2) (hr : 0 < r) (hr₁ : r < 1) {z : ℂ} (hz : 0 < z.im)
    (F : AngularProfilePair) (hF : F ∈ angularWeightedGraphSpace hr₁)
    (hPos : ∀ x : AngularSegment, 0 < (F.1 x).re)
    {U : ℂ → AngularProfilePair → AngularProfilePair}
    (hU : IsWeightedAngularUpsilon (α/2) hr₁ U) (hFix : U z F = F)
    (hSector : sector (α/2) (F.1 ⟨1,zero_le_one,le_rfl⟩/(Real.Gamma (1-α/2):ℂ))) :
    stieltjes α z = Complex.I*scalarMomentTransform (α/2) 1 z (F.1 ⟨1,zero_le_one,le_rfl⟩) := by
  apply stieltjes_eq_angularScalarMoment_of_endpoint hα hz hSector
  have h := (hU z hz F hF hPos).2 angularRealEndpoint
  rw [hFix,angularDirection_realEndpoint] at h
  exact h.trans (angularUpsilonTransform_realEndpoint (half_pos hα.1)
    (by linarith [hα.2]) hr hr₁ hz.le F hF hPos)

end LevyProbe
