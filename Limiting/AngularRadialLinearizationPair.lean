module

public import Limiting.AngularRadialLinearizationDerivative
public import Limiting.SmoothWeightedUpsilon

/-! Weighted-pair estimates for the small-height radial remainder. -/

@[expose] public section

noncomputable section

open Set
open scoped Real

namespace LevyProbe

/-- The radial layer on a smooth angular input, including its weighted derivative. -/
def smoothAngularRadialProfile {β r a : ℝ} (hβ : 0 < β) (hr : 0 < r) (ha : 0 < a)
    {h : ℂ} (hh : 0 ≤ h.re) {H d : ℝ → ℂ} (hH : Continuous H) (hd : Continuous d)
    (hD : ∀ x, HasDerivAt H (d x) x) : AngularProfilePair :=
  angularC1Pair hr (continuous_angularSmoothRadial hβ ha hh hH hd hD)
    (continuous_angularSmoothRadialDerivative hβ ha hh hH hd hD)

theorem smoothAngularRadialProfile_mem_graph {β r a : ℝ} (hβ : 0 < β) (hr : 0 < r) (hr₁ : r < 1)
    (ha : 0 < a) {h : ℂ} (hh : 0 ≤ h.re) {H d : ℝ → ℂ}
    (hH : Continuous H) (hd : Continuous d) (hD : ∀ x, HasDerivAt H (d x) x) :
    smoothAngularRadialProfile hβ hr ha hh hH hd hD ∈ angularWeightedGraphSpace hr₁ := by
  unfold smoothAngularRadialProfile
  exact angularC1Pair_mem_graph hr hr₁ _ _ (hasDerivAt_angularSmoothRadial hβ ha hh hH hd hD)

/-- The radial remainder on smooth weighted pairs is Lipschitz with a constant
proportional to the height and the distances of both profiles from the seed. -/
theorem exists_norm_smoothAngularRadialProfile_linearization_sub_le {β r a q : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (ha : 0 < a) (hq : a ≤ q) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {h : ℂ} (hh : 0 ≤ h.re)
      {H d G e : ℝ → ℂ} (hH : Continuous H) (hd : Continuous d) (hHd : ∀ x, HasDerivAt H (d x) x)
      (hG : Continuous G) (he : Continuous e) (hGe : ∀ x, HasDerivAt G (e x) x),
      (∀ x ∈ Icc 0 1, a ≤ (H x).re) → (∀ x ∈ Icc 0 1, a ≤ (G x).re) →
      let F := angularC1Pair hr hH hd
      let J := angularC1Pair hr hG he
      let C : AngularProfilePair := (ContinuousMap.const AngularSegment (q:ℂ),0)
      ‖smoothAngularRadialProfile hβ hr ha hh hH hd hHd -
        smoothAngularRadialProfile hβ hr ha hh hG he hGe + ((q:ℂ)^2)⁻¹ • (F-J)‖ ≤
        L*(‖h‖+‖F-C‖+‖J-C‖)*‖F-J‖ := by
  obtain ⟨A,hA,hVal⟩ := exists_norm_angularSmoothRadial_linearization_sub_le hβ ha hq
  obtain ⟨B,hB,hDer⟩ := exists_norm_weightedAngularSmoothRadialDerivative_linearization_sub_le hβ hr.le ha hq
  let L := max A B
  have hL : 0 ≤ L := hA.trans (le_max_left _ _)
  refine ⟨L,hL,?_⟩
  intro h hh H d G e hH hd hHd hG he hGe hHfloor hGfloor F J C
  let R := smoothAngularRadialProfile hβ hr ha hh hH hd hHd
  let S := smoothAngularRadialProfile hβ hr ha hh hG he hGe
  let k := ((q:ℂ)^2)⁻¹
  let t := ‖F-J‖
  let D := ‖h‖+‖F-C‖+‖J-C‖
  let P := R-S+k • (F-J)
  have hD : 0 ≤ D := by unfold D; positivity
  have hValueNorm (x : AngularSegment) : ‖H x-G x‖ ≤ t :=
    ((F-J).1.norm_coe_le_norm x).trans (le_max_left _ _)
  have hHseed (x : AngularSegment) : ‖H x-(q:ℂ)‖ ≤ ‖F-C‖ :=
    ((F-C).1.norm_coe_le_norm x).trans (le_max_left _ _)
  have hGseed (x : AngularSegment) : ‖G x-(q:ℂ)‖ ≤ ‖J-C‖ :=
    ((J-C).1.norm_coe_le_norm x).trans (le_max_left _ _)
  change max ‖P.1‖ ‖P.2‖ ≤ L*D*t
  apply max_le
  · refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    have hP : P.1 x = angularSmoothRadial β a h H x-angularSmoothRadial β a h G x+k*(H x-G x) := by
      simp [P,R,S,F,J,smoothAngularRadialProfile,angularC1Pair,smul_eq_mul]
    rw [hP]
    calc
      _ ≤ A*(‖h‖+‖H x-(q:ℂ)‖+‖G x-(q:ℂ)‖)*‖H x-G x‖ :=
        hVal hh x.property (hHfloor x x.property) (hGfloor x x.property)
      _ ≤ L*D*t := mul_le_mul
        (mul_le_mul (le_max_left _ _) (add_le_add (add_le_add le_rfl (hHseed x)) (hGseed x))
          (by positivity) hL) (hValueNorm x) (norm_nonneg _) (mul_nonneg hL hD)
  · refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    let w := angularCenterWeight (x:ℝ)^r
    let JH := angularSmoothRadialDerivative β a h H d x
    let JG := angularSmoothRadialDerivative β a h G e x
    have hTang : ‖w • (d x-e x)‖ ≤ t := by
      have h : ‖(F-J).2 x‖ ≤ t := ((F-J).2.norm_coe_le_norm x).trans (le_max_right _ _)
      change ‖(w:ℂ)*d x-(w:ℂ)*e x‖ ≤ t at h
      rwa [← mul_sub,← Complex.real_smul] at h
    have hE : ‖w • e x‖ ≤ ‖J-C‖ := by
      have h : ‖(J-C).2 x‖ ≤ ‖J-C‖ := ((J-C).2.norm_coe_le_norm x).trans (le_max_right _ _)
      change ‖(w:ℂ)*e x-0‖ ≤ _ at h
      rwa [sub_zero,← Complex.real_smul] at h
    have hP : P.2 x = (w:ℂ)*JH-(w:ℂ)*JG+k*((w:ℂ)*d x-(w:ℂ)*e x) := by
      simp [P,R,S,F,J,smoothAngularRadialProfile,angularC1Pair,smul_eq_mul,w,JH,JG]
    rw [hP]
    rw [show (w:ℂ)*JH-(w:ℂ)*JG+k*((w:ℂ)*d x-(w:ℂ)*e x) =
      w • (JH-JG+k*(d x-e x)) by rw [Complex.real_smul]; ring]
    calc
      _ ≤ B*(‖h‖+‖H x-(q:ℂ)‖+‖w • e x‖)*t := hDer hh x.property
        (hHfloor x x.property) (hGfloor x x.property) (norm_nonneg _) (hValueNorm x) hTang
      _ ≤ L*D*t := mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right _ _) (add_le_add (add_le_add le_rfl (hHseed x)) hE)
          (by positivity) hL) (norm_nonneg _)

end LevyProbe
