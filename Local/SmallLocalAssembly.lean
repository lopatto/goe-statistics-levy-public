module

public import Local.SmallBootstrapCenter
public import Local.SmallBootstrapRecovery
public import Local.SmallBootstrapClosure
public import Local.SmallBootstrapRates
public import Limiting.AngularScalarCalibration

/-! Assemble the near-zero rectangle from the angular branch and moment formulas. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

/-- `estimategzfomega`, `gzfestimate`: the precise positive branch data consumed by
the finite-size recovery and height propagation. -/
def SmallLocalAngularBranch (β r : ℝ) (hr : r < 1) : Prop :=
  ∃ U, IsWeightedAngularUpsilon β hr U ∧
    (∀ ε, UniformPositiveAngularLipschitz hr ε U) ∧
    ∃ t > 0, t ≤ 1 ∧ ∃ radius > 0, ∃ S > 0, ∃ K > 0, ∃ L ≥ 0,
      ∃ Ω : ℂ → AngularProfilePair,
      let q := angularZeroSeedValue β
      let seed := angularConstantProfile (q:ℂ)
      ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ t →
        Ω z ∈ angularWeightedGraphSpace hr ∧ U z (Ω z) = Ω z ∧
        ‖Ω z-seed‖ ≤ min (radius/8) (L*‖z‖) ∧ ‖Ω z‖ ≤ K ∧
        (∀ a : AngularSegment, q/2 ≤ ((Ω z).1 a).re) ∧
        ∀ F : AngularProfilePair, F ∈ angularWeightedGraphSpace hr →
          ‖F-Ω z‖ ≤ radius → ‖F-Ω z‖ ≤ S*‖F-U z F‖

/-- `s1zomegammualpha`: the angular operator evaluated at the real endpoint. -/
def SmallLocalEndpointIdentity : Prop :=
  ∀ {β r : ℝ}, 0 < β → β < 1 → 0 < r → ∀ hr : r < 1,
    ∀ {U : ℂ → AngularProfilePair → AngularProfilePair}, IsWeightedAngularUpsilon β hr U →
    ∀ {z : ℂ}, 0 < z.im → ∀ F : AngularProfilePair,
      F ∈ angularWeightedGraphSpace hr →
      (∀ a : AngularSegment, 0 < (F.1 a).re) →
      (U z F).1 ⟨1,zero_le_one,le_rfl⟩ =
        (Real.Gamma (1-β):ℂ)*angularProfileScalarMomentTransform β β z F

/-- The absolute second moment has a uniform bound from the branch's positive
profile floor, including as the spectral height decreases to zero. -/
def SmallLocalAbsoluteMomentBound : Prop :=
  ∀ {β : ℝ}, 0 < β → β < 1 → ∀ a > 0, ∃ M > 0,
    ∀ (z : ℂ) (F : AngularProfilePair), 0 < z.im →
      (∀ v : AngularSegment, a ≤ (F.1 v).re) →
      ‖angularProfileAbsoluteMomentTransform β 2 z F‖ ≤ M

/-- The positive, locally unique branch selected at the angular zero seed.
The height determines a rectangle entirely inside its domain. -/
def IsSmallLocalReferenceBranch (β r : ℝ) (hr : r < 1) (Ω : ℂ → AngularProfilePair)
    (height : ℝ) : Prop :=
  ∃ U, IsWeightedAngularUpsilon β hr U ∧ ∃ t > 0, 2*height ≤ t ∧
    ∃ a > 0, ∃ L ≥ 0, let seed := angularConstantProfile (angularZeroSeedValue β : ℂ)
    ∀ z, 0 < z.im → ‖z‖ ≤ t →
      Ω z ∈ angularWeightedGraphSpace hr ∧ U z (Ω z) = Ω z ∧
      (∀ u : AngularSegment, angularZeroSeedValue β/2 ≤ ((Ω z).1 u).re) ∧
      angularArcWeightedNorm β r (Ω z - seed) ≤ min a (L*‖z‖) ∧
      ∀ F : AngularProfilePair, F ∈ angularWeightedGraphSpace hr →
        angularArcWeightedNorm β r (F - seed) ≤ a → U z F = F → F = Ω z

private theorem smallRemovalRectangleBounds_restrict {α q H rate H' : ℝ}
    {p : RemovalCutoff α} {law : EntryLaw α} {K K' : Set ℝ}
    (hK : K' ⊆ K) (hH : H' ≤ H) (h : SmallRemovalRectangleBounds p law K q H rate) :
    SmallRemovalRectangleBounds p law K' q H' rate := by
  obtain ⟨C,hC,n₀,h⟩ := h
  refine ⟨C,hC,n₀,fun n hn hn₀ => ?_⟩
  have hRect {E η : ℝ} (hz : InRectangle K' (Real.rpow n (-q)) H' E η) :
      InRectangle K (Real.rpow n (-q)) H E η :=
    ⟨hK hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.trans hH⟩
  have hLaw := h n hn hn₀
  constructor
  · refine (measureReal_mono ?_).trans hLaw.1
    rintro x ⟨E,η,hz,hx⟩
    exact ⟨E,η,hRect hz,hx⟩
  · refine (measureReal_mono ?_).trans hLaw.2
    rintro x ⟨E,η,i,hz,hx⟩
    exact ⟨E,η,i,hRect hz,hx⟩

/-- `localsmallalpha`: the fixed branch supplies the law-independent rectangle,
the deterministic moment estimates, and the finite-size probability bounds. -/
theorem exists_smallRemovalRectangle_of_angularBranch_and_scalarCalibration {α δ κ : ℝ}
    (hBranch : ∀ {β r : ℝ}, 0 < β → β < 1 → 0 < r → ∀ hr : r < 1,
      SmallLocalAngularBranch β r hr)
    (hEndpoint : SmallLocalEndpointIdentity)
    (hAbs : SmallLocalAbsoluteMomentBound)
    (hα : α ∈ Ioo 0 2) (p : RemovalCutoff α)
    (hδ : 0 < δ) (hδ₁ : δ < 1/2) (hδθ : δ < removalComparisonExponent p/2)
    (hκ₀ : 0 < κ) (hκ : κ < α*δ/4) :
    let β := α/2
    let s := β*(1-δ)
    let r := 1-β+s
    let hs : 0 < s := mul_pos (half_pos hα.1) (by linarith)
    let hr₁ : r < 1 := by
      have h := mul_pos (half_pos hα.1) hδ
      dsimp [r,s,β]
      nlinarith only [h]
    ∃ Ω : ℂ → AngularProfilePair, ∃ Cstar > 0,
      IsSmallLocalReferenceBranch β r hr₁ Ω (1/Cstar) ∧
      (∀ E ∈ Icc (-(1/Cstar)) (1/Cstar), ∀ η ∈ Ioc 0 (1/Cstar),
        let z : ℂ := (E:ℂ)+Complex.I*(η:ℂ)
        stieltjes α z = Complex.I*angularProfileScalarMomentTransform β 1 z (Ω z)) ∧
      ∀ law : EntryLaw α,
        (∀ᶠ n : ℕ in atTop, ∀ (j : Fin n) (E η : ℝ) (hη : 0 < η),
          InRectangle (Icc (-(1/Cstar)) (1/Cstar)) ((n:ℝ)^(δ-1/2)) (1/Cstar) E η →
          let z : ℂ := (E:ℂ)+Complex.I*(η:ℂ)
          ‖smallAlphaGammaProfile hα hs p law j E η hη - Ω z‖ ≤ (n:ℝ)^(-κ) ∧
          ‖(smallDiagonalSecondMoment (removedLawAtCutoff p law n) j E η:ℂ) -
            angularProfileAbsoluteMomentTransform β 2 z (Ω z)‖ ≤ (n:ℝ)^(-κ)) ∧
        SmallRemovalRectangleBounds p law (Icc (-(1/Cstar)) (1/Cstar)) (1/2-δ) (1/Cstar) κ := by
  intro β s r hs₀ hr₁
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp [β]; linarith [hα.2]
  have hs : s ∈ Ioo 0 β := ⟨hs₀,mul_lt_of_lt_one_right hβ (by linarith)⟩
  have hr : 0 < r := by dsimp [r]; linarith [hs.1]
  have hrWeight : 0 ≤ r+β-1 := by dsimp [r]; linarith only [hs.1]
  have hrWeight₁ : r+β-1 ≤ 1 := by dsimp [r]; linarith only [hs.2,hβ₁]
  let q := angularZeroSeedValue β
  let Γ := Real.Gamma (1-β)
  let Ω₀ := angularConstantProfile (q:ℂ)
  have hq := angularZeroSeedValue_pos hβ hβ₁
  have hΓ := Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)
  obtain ⟨U,hU,hLip,t,ht,ht₁,radius,hR,S,hS,K,hK,L,hL,Ω,hΩ⟩ :=
    hBranch hβ hβ₁ hr hr₁
  obtain ⟨ρ,hρ,hSector⟩ := exists_angularEndpoint_sector_radius hβ hβ₁
  obtain ⟨M,hM,hMbound⟩ := hAbs hβ hβ₁ (q/2) (half_pos hq)
  let a := min (radius/4) (q/8)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  let tRef := min t (a/(12*(L+1)))
  have htRef : 0 < tRef := lt_min ht (by positivity)
  let w := min (tRef/2) (ρ/(4*(L+1)))
  have hw : 0 < w := lt_min (half_pos htRef) (by positivity)
  have hwRef : w ≤ tRef/2 := min_le_left _ _
  have hwt : w ≤ t/2 := hwRef.trans (by linarith only [min_le_left t (a/(12*(L+1)))])
  have hwρ : w ≤ ρ/(4*(L+1)) := min_le_right _ _
  let z (E η : ℝ) : ℂ := (E:ℂ)+(η:ℂ)*Complex.I
  let Ω' (E η : ℝ) := Ω (z E η)
  have hzIm (E η : ℝ) : (z E η).im = η := by simp [z,Complex.mul_im]
  have hzNorm (E η : ℝ) (hE : |E| ≤ w) (hη : 0 < η) (hη' : η ≤ w) :
      ‖z E η‖ ≤ 2*w := by
    have hm := norm_add_le (E:ℂ) ((η:ℂ)*Complex.I)
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hη] at hm
    dsimp [z]
    linarith
  have hBranchRect (E η : ℝ) (hE : |E| ≤ w) (hη : 0 < η) (hη' : η ≤ w) :=
    hΩ (z E η) (by rwa [hzIm]) ((hzNorm E η hE hη hη').trans (by linarith))
  obtain ⟨H,hH,hHw,d,hd,hdw,hSeed⟩ := exists_smallBootstrap_topEdge_of_seed
    hα hs p hw hw hR Ω' (fun E η hη hη' hE =>
      ((hBranchRect E η hE hη hη'.le).2.2.1.trans (min_le_left _ _)).trans (by linarith))
  let ε := min (min (δ/2) (H^2)) (min (q/(4*Γ)) (1/(4*M)))
  have hε : 0 < ε := lt_min (lt_min (half_pos hδ) (pow_pos hH 2))
    (lt_min (by positivity) (by positivity))
  have hεδ : ε ≤ δ/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hεH : ε ≤ H^2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεq : ε ≤ q/(4*Γ) := (min_le_right _ _).trans (min_le_left _ _)
  have hεM : ε ≤ 1/(4*M) := (min_le_right _ _).trans (min_le_right _ _)
  have hε₁ : ε ≤ 1 := by linarith
  have hMid : 2*Γ*ε ≤ q/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*Γ)).mp hεq
    nlinarith
  have hMε : M ≤ ε⁻¹/4 := by
    have h := inv_anti₀ hε hεM
    rw [one_div,inv_inv] at h
    linarith
  have hEw (E : ℝ) (hE : E ∈ Icc (-d) d) : |E| ≤ w :=
    (abs_le.mpr ⟨(neg_le_neg hdw).trans hE.1,hE.2.trans hdw⟩)
  let J (E η : ℝ) := angularProfileAbsoluteMomentTransform β 2 (z E η) (Ω' E η)
  let W : Set ℂ := {ζ | 0 < ζ.im ∧ ‖ζ‖ ≤ t}
  have hzW (E η : ℝ) (hE : E ∈ Icc (-d) d) (hη : 0 < η) (hη' : η ≤ H) :
      z E η ∈ W :=
    ⟨by rwa [hzIm],(hzNorm E η (hEw E hE) hη (hη'.trans hHw.le)).trans (by linarith)⟩
  have hScalar (E η : ℝ) (hE : E ∈ Icc (-d) d) (hη : 0 < η) (hη' : η ≤ H) :
      stieltjes α (z E η) = Complex.I*angularProfileScalarMomentTransform β 1 (z E η) (Ω' E η) := by
    let x₁ : AngularSegment := ⟨1,zero_le_one,le_rfl⟩
    let ζ := z E η
    let P := Ω ζ
    have hz₀ : 0 < ζ.im := by simpa [ζ,hzIm] using hη
    have hP := hΩ ζ hz₀ (hzW E η hE hη hη').2
    have hEval : ‖P.1 x₁-(q:ℂ)‖ ≤ ‖P-Ω₀‖ := by
      change ‖(P-Ω₀).1 x₁‖ ≤ ‖P-Ω₀‖
      exact ((P-Ω₀).1.norm_coe_le_norm x₁).trans (le_max_left _ _)
    have hzρ : L*‖ζ‖ < ρ := by
      have hζ : ‖ζ‖ ≤ 2*w := hzNorm E η (hEw E hE) hη (hη'.trans hHw.le)
      have hBound := (le_div_iff₀ (by positivity : 0 < 4*(L+1))).mp hwρ
      nlinarith [mul_le_mul_of_nonneg_left hζ hL]
    have hSec := hSector (P.1 x₁) <|
      (hEval.trans (hP.2.2.1.trans (min_le_right _ _))).trans_lt hzρ
    apply stieltjes_eq_angularScalarMoment_of_endpoint hα hz₀ hSec
    have hEq := hEndpoint hβ hβ₁ hr hr₁ hU hz₀ P hP.1
      (fun v => (half_pos hq).trans_le (hP.2.2.2.2.1 v))
    rwa [hP.2.1] at hEq
  let width := min d H
  have hWidth : 0 < width := lt_min hd hH
  have hκδ : κ < δ := hκ.trans (by nlinarith only [mul_pos (sub_pos.mpr hα.2) hδ,hδ])
  have hEwidth : Icc (-width) width ⊆ Icc (-d) d :=
    fun E hE => ⟨(neg_le_neg (min_le_left d H)).trans hE.1,hE.2.trans (min_le_left d H)⟩
  refine ⟨Ω,1/width,one_div_pos.mpr hWidth,?_⟩
  rw [one_div_one_div]
  refine ⟨?_,?_,fun law => ?_⟩
  · refine ⟨U,hU,tRef,htRef,?_,a,ha,12*L,by positivity,?_⟩
    · have hw' : width ≤ w := (min_le_right d H).trans hHw.le
      linarith only [hw',hwRef]
    · intro seed ζ hζ hζt
      have h := hΩ ζ hζ (hζt.trans (min_le_left _ _))
      have hArc : angularArcWeightedNorm β r (Ω ζ - seed) ≤ (12*L)*‖ζ‖ :=
        (angularArcWeightedNorm_le hβ.le hβ₁.le hr.le hrWeight hrWeight₁ _).trans <|
          (mul_le_mul_of_nonneg_left (h.2.2.1.trans (min_le_right _ _)) (by norm_num)).trans_eq (by ring)
      have hArcA : (12*L)*‖ζ‖ ≤ a := by
        have hζA : ‖ζ‖ ≤ a/(12*(L+1)) := hζt.trans (min_le_right _ _)
        have hAux := (le_div_iff₀ (by positivity : 0 < 12*(L+1))).mp hζA
        nlinarith only [hAux,norm_nonneg ζ]
      refine ⟨h.1,h.2.1,h.2.2.2.2.1,le_min (hArc.trans hArcA) hArc,?_⟩
      intro F hF hFseed hFix
      have hFnorm : ‖F-Ω₀‖ ≤ radius/2 := by
        have hFa := (norm_angularProfilePair_le_arcWeightedNorm hβ.le hβ₁.le hr.le hrWeight hrWeight₁
          (F-seed)).trans (mul_le_mul_of_nonneg_left hFseed (by norm_num))
        exact hFa.trans (by linarith only [min_le_left (radius/4) (q/8)])
      have hNear := (norm_add_le (F-Ω₀) (Ω₀-Ω ζ)).trans
        (add_le_add hFnorm (norm_sub_rev (Ω ζ) Ω₀ ▸ h.2.2.1.trans (min_le_left _ _)))
      rw [sub_add_sub_cancel] at hNear
      have hR' : ‖F-Ω ζ‖ ≤ radius := hNear.trans (by linarith only [hR])
      have hZero := h.2.2.2.2.2 F hF hR'
      rw [hFix,sub_self,norm_zero,mul_zero] at hZero
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hZero (norm_nonneg _)))
  · intro E hE η hη
    simpa only [z,mul_comm Complex.I (η:ℂ)] using
      hScalar E η (hEwidth hE) hη.1 (hη.2.trans (min_le_right _ _))
  have hRect := smallRectangle_and_moments_of_recovery hα hδ hδ₁ hε hR hH
    (by linarith : -d ≤ d) hκ₀ hκδ p law Ω₀ Ω' J ?_ ?_ ?_
  · refine ⟨hRect.1.mono (fun n h j E η hη hR => ?_),?_⟩
    · simpa only [Ω',J,z,mul_comm Complex.I (η:ℂ),smallAngularMean,smallAlphaGammaProfile] using
        h j E (hEwidth hR.1) η hη hR.2.2.1 (hR.2.2.2.trans (min_le_right _ _))
    · exact smallRemovalRectangleBounds_restrict hEwidth (min_le_right d H) hRect.2
  · intro E hE η hη
    have hζ := hzW E η hE hη.1 hη.2
    have hP := hΩ (z E η) hζ.1 hζ.2
    refine ⟨hP.2.2.1.trans (min_le_left _ _),hMid.trans ?_,
      (hMbound (z E η) (Ω' E η) hζ.1 hP.2.2.2.2.1).trans hMε⟩
    exact hP.2.2.2.2.1 ⟨1/2,by constructor <;> norm_num⟩
  · filter_upwards [hSeed ε hε (by linarith only [hMid,hq, mul_nonneg hΓ.le hε.le]) hεH law]
      with n hn
    intro j E hE
    exact hn j E (abs_le.mpr hE)
  · obtain ⟨A,hA,hRec⟩ := eventually_smallBootstrap_recovery_at_rate hα p law hδ hδ₁ hδθ hκ
      ⟨hε,hε₁⟩ hεδ hs rfl hS (half_pos hq) hK W Ω U hU (hLip ε)
      (fun ζ hζ => let h := hΩ ζ hζ.1 hζ.2; ⟨h.1,h.2.2.2.1,h.2.2.2.2.1⟩)
      (fun ζ hζ _ => (hΩ ζ hζ.1 hζ.2).2.2.2.2.2)
    refine ⟨A,hA,?_⟩
    filter_upwards [hRec] with n hn
    intro j E hE η hη hLow hHigh P hAd
    have hζ := hzW E η hE hη hHigh
    have hInv : 1 ≤ ε⁻¹ := by simpa only [inv_one] using inv_anti₀ hε hε₁
    have hZ : ‖z E η‖ ≤ ε⁻¹ := hζ.2.trans (ht₁.trans hInv)
    obtain ⟨hWeighted,hScalarMom,hAbsMom,hTail⟩ := hn j E η hη hLow hζ hZ hAd
    refine ⟨hWeighted,?_,hAbsMom,hTail⟩
    have hEq := hScalar E η hE hη hHigh
    rw [mul_comm Complex.I (η:ℂ)]
    rw [hEq]
    exact norm_removedTraceMeanAtCutoff_sub_le p law j E η hη _ hScalarMom

/-- `localsmallalpha3`: exact removal local-law assembly under the analytic
angular branch, scalar endpoint, and absolute-moment bounds. -/
theorem smallLocal_of_angularBranch_and_scalarCalibration
    (hBranch : ∀ {β r : ℝ}, 0 < β → β < 1 → 0 < r → ∀ hr : r < 1,
      SmallLocalAngularBranch β r hr)
    (hEndpoint : SmallLocalEndpointIdentity)
    (hAbs : SmallLocalAbsoluteMomentBound) : SmallLocal := by
  refine ⟨∅,⟨empty_subset _,countable_empty,?_⟩,?_⟩
  · intro α _
    refine ⟨1,zero_lt_one,?_⟩
    simp
  intro α hα _ p
  obtain ⟨δ,hδ,hδθ,hδ₁,hCut⟩ := exists_smallBootstrapDelta hα p
  have hκ₀ : 0 < α*δ/8 := div_pos (mul_pos hα.1 hδ) (by norm_num)
  have hκ : α*δ/8 < α*δ/4 := by nlinarith only [mul_pos hα.1 hδ]
  obtain ⟨Ω,Cstar,hCstar,_,_,hLaw⟩ := exists_smallRemovalRectangle_of_angularBranch_and_scalarCalibration
    hBranch hEndpoint hAbs hα p.toRemovalCutoff hδ hδ₁ hδθ hκ₀ hκ
  refine ⟨δ,hδ,hCut,Cstar,hCstar,fun law => ?_⟩
  exact (smallRemovalRectangleBounds_project p law _ _ _ _).mp (hLaw law).2

end LevyProbe
