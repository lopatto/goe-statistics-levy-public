module

public import EntryLaw.SmallAlphaMomentTheorem
public import Local.SmallBootstrapPropagation
public import Local.SmallBootstrapResidualRate

/-! The exact pointwise moment recovery from the weighted branch and its residual bound. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Real

namespace LevyProbe

/-- `localsmallalpha`: within the source stability neighborhood, the quantitative
cavity estimates recover the weighted profile and both moments at the final rate.
The weighted deterministic operator and branch estimates enter as hypotheses. -/
theorem eventually_smallBootstrap_recovery_at_rate {α δ ε s κ radius S d KΩ : ℝ} (hα : α ∈ Ioo 0 2)
    (p : RemovalCutoff α) (law : EntryLaw α) (hδ : 0 < δ) (hδ₁ : δ < 1/2)
    (hδθ : δ < removalComparisonExponent p/2) (hκ : κ < α*δ/4)
    (hε : ε ∈ Ioc 0 1) (hε₂ : ε ≤ δ/2)
    (hs : s ∈ Ioo 0 (α/2)) (hsEq : s = α/2*(1-δ)) (hS : 0 < S) (hd : 0 < d) (hKΩ : 0 < KΩ)
    (W : Set ℂ) (Ω : ℂ → AngularProfilePair) (U : ℂ → AngularProfilePair → AngularProfilePair)
    (hU : IsWeightedAngularUpsilon (α/2) (show 1-α/2+s < 1 by linarith [hs.2]) U)
    (hLip : UniformPositiveAngularLipschitz (show 1-α/2+s < 1 by linarith [hs.2]) ε U)
    (hΩ : ∀ z ∈ W, Ω z ∈ angularWeightedGraphSpace (show 1-α/2+s < 1 by linarith [hs.2]) ∧
      ‖Ω z‖ ≤ KΩ ∧ ∀ a : AngularSegment, d ≤ ((Ω z).1 a).re)
    (hStability : ∀ z ∈ W, 0 < z.im → ∀ F : AngularProfilePair,
      F ∈ angularWeightedGraphSpace (show 1-α/2+s < 1 by linarith [hs.2]) →
      ‖F-Ω z‖ ≤ radius → ‖F-Ω z‖ ≤ S*‖F-U z F‖) :
    let β := α/2
    let hβ : 0 < β := half_pos hα.1
    let hβ₁ : β < 1 := by dsimp [β]; linarith [hα.2]
    ∃ A > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (j : Fin n) (E η : ℝ) (hη : 0 < η), (n:ℝ)^(δ-1/2) ≤ η →
      let z : ℂ := (E:ℂ)+(η:ℂ)*Complex.I
      z ∈ W → ‖z‖ ≤ ε⁻¹ →
      let P := removedLawAtCutoff p law n
      SmallBootstrapAdmissible hβ hβ₁ hs.1 P j E η hη (Ω z) ε radius →
      let γ := smallAngularMean hβ hβ₁ hs.1 P j E η hη
      let k := (n:ℝ)^(-κ)
      ‖γ-Ω z‖ ≤ k ∧
      ‖(∫ x, -Complex.I*diagonalResolvent x j E η ∂P)-angularProfileScalarMomentTransform β 1 z (Ω z)‖ ≤ k/2 ∧
      ‖(smallDiagonalSecondMoment P j E η : ℂ)-angularProfileAbsoluteMomentTransform β 2 z (Ω z)‖ ≤ k ∧
      P.real {x | ∃ i : Fin n, A*(Real.log n)^A < ‖diagonalResolvent x i E η‖} ≤
        A*Real.exp (-(Real.log n)^2/A) := by
  intro β hβ hβ₁
  let r := 1-β+s
  have hr : 0 < r := by dsimp [r]; linarith [hs.1]
  have hr₁ : r < 1 := by dsimp [r,β]; linarith [hs.2]
  have hR : 0 ≤ r+β-1 := by dsimp [r]; linarith [hs.1]
  have hR₁ : r+β-1 ≤ 1 := by dsimp [r,β]; linarith [hs.2,hα.2]
  let Γ := Real.Gamma (1-β)
  let c := Γ*Real.cos (Real.pi*β/2)*ε
  have hΓ : 0 < Γ := Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)
  have hCos : 0 < Real.cos (Real.pi*β/2) := by
    apply Real.cos_pos_of_mem_Ioo
    exact ⟨by nlinarith [mul_pos Real.pi_pos hβ],by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hβ₁)]⟩
  have hc : 0 < c := mul_pos (mul_pos hΓ hCos) hε.1
  let dip := min c d
  let K := max (Γ*max 1 (2*β)*ε^(-β/2)) KΩ
  have hK : 0 < K := hKΩ.trans_le (le_max_right _ _)
  have hDip : 0 < dip := lt_min hc hd
  obtain ⟨L₁,hL₁,hM₁⟩ := uniformPositiveAngularLipschitz_scalarMoment (ε := ε)
    hβ zero_lt_one hr₁ dip K hDip hK
  obtain ⟨L₂,hL₂,hM₂⟩ := uniformPositiveAngularLipschitz_absoluteMoment (ε := ε)
    hβ hβ₁.le (by norm_num : (0:ℝ) < 2) hr₁ dip K hDip hK
  let a := (2*(1+2*S+2*S*L₁+2*S*L₂))⁻¹
  have ha₀ : 0 < a := by unfold a; positivity
  have ha₁ : a+L₁*(2*S*a) ≤ 1/2 := by
    have hpos : 0 < 2*(1+2*S+2*S*L₁+2*S*L₂) := by positivity
    unfold a
    field_simp
    nlinarith only [hS,mul_nonneg hS.le hL₂]
  have ha₂ : a+L₂*(2*S*a) ≤ 1 := by
    have hpos : 0 < 2*(1+2*S+2*S*L₁+2*S*L₂) := by positivity
    unfold a
    field_simp
    nlinarith only [hS,mul_nonneg hS.le hL₁,mul_nonneg hS.le hL₂]
  have haS : 2*S*a ≤ 1 := by
    have hpos : 0 < 2*(1+2*S+2*S*L₁+2*S*L₂) := by positivity
    unfold a
    field_simp
    nlinarith only [hS,mul_nonneg hS.le hL₁,mul_nonneg hS.le hL₂]
  obtain ⟨A,hA,h₁⟩ := eventually_smallAlpha_approximateFixedPoint hα hs hε zero_lt_one p law U hU hLip
  obtain ⟨B,hB,h₂⟩ := eventually_smallAlpha_approximateFixedPoint hα hs hε (by norm_num : (0:ℝ)<2) p law U hU hLip
  have hRate₁ := eventually_smallBootstrap_residual_at_rate hα p hδ hδθ hδ₁ hε₂ hκ hA ha₀
  have hRate₂ := eventually_smallBootstrap_residual_at_rate hα p hδ hδθ hδ₁ hε₂ hκ hB ha₀
  refine ⟨A,hA,?_⟩
  filter_upwards [h₁,h₂,hRate₁,hRate₂] with n h₁ h₂ hA' hB'
  intro j E η hη hFloor z hz hzSize P hAd γ k
  have hIm : z.im = η := by simp [z,Complex.mul_im]
  have hz₀ := hIm ▸ hη
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  obtain ⟨_,_,_,hHeight,_⟩ := smallBootstrap_errorBounds_atCutoff hα p hδ hδθ hδ₁ hε₂ hn hFloor
  rw [← hsEq] at hHeight hA' hB'
  obtain ⟨hNear,hLo,hUp⟩ := hAd
  obtain ⟨hw,hi,_,_,htail⟩ := h₁ j E η hη hzSize hHeight hLo hUp
  obtain ⟨_,_,hj,_,_⟩ := h₂ j E η hη hzSize hHeight hLo hUp
  have hzEq : (E:ℂ)+(η:ℂ)*Complex.I = z := rfl
  rw [hzEq] at hw hi hj
  have hGraph : γ ∈ angularWeightedGraphSpace hr₁ := smallAlphaGammaProfile_mem_graph hα hs p law j E η hη
  have hΓnorm : ‖γ‖ ≤ K := (norm_angularDiagonalMean_le_of_second_moment hβ hβ₁ hs.1 P j E η hη hUp).trans
    (le_max_left _ _)
  have hΓpos (u : AngularSegment) : dip ≤ (γ.1 u).re := (min_le_left _ _).trans
    (angularDiagonalMean_re_lower_on_segment hβ hβ₁ hs.1 hε.1 P j E η hη hLo u).2
  obtain ⟨hΩGraph,hΩnorm,hΩpos⟩ := hΩ z hz
  have hΩpos' (u : AngularSegment) : dip ≤ ((Ω z).1 u).re := (min_le_right _ _).trans (hΩpos u)
  have hΩnorm' : ‖Ω z‖ ≤ K := hΩnorm.trans (le_max_right _ _)
  have hw' : angularArcWeightedNorm β r (γ-U z γ) ≤ a*k := hw.trans (hA' η hFloor)
  have hwN : ‖γ-U z γ‖ ≤ 2*(a*k) := (norm_angularProfilePair_le_arcWeightedNorm hβ.le hβ₁.le
    hr.le hR hR₁ _).trans (mul_le_mul_of_nonneg_left hw' (by norm_num))
  have hRecovered : ‖γ-Ω z‖ ≤ (2*S*a)*k := (hStability z hz hz₀ γ hGraph hNear).trans <|
    (mul_le_mul_of_nonneg_left hwN hS.le).trans_eq (by ring)
  have hk : 0 ≤ k := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hi' : ‖(∫ x, -Complex.I*diagonalResolvent x j E η ∂P)-angularProfileScalarMomentTransform β 1 z γ‖ ≤ a*k := by
    simpa only [Complex.ofReal_one,Complex.cpow_one,β,P,γ,smallAngularMean,smallAlphaGammaProfile,k]
      using hi.trans (hA' η hFloor)
  have hj' : ‖(smallDiagonalSecondMoment P j E η : ℂ)-angularProfileAbsoluteMomentTransform β 2 z γ‖ ≤ a*k := by
    simpa only [smallDiagonalSecondMoment,Real.rpow_two,β,P,γ,smallAngularMean,smallAlphaGammaProfile,k]
      using hj.trans (hB' η hFloor)
  have hL₁' := hM₁ z hz₀ hzSize γ (Ω z) hGraph hΩGraph hΓnorm hΩnorm' hΓpos hΩpos'
  have hL₂' := hM₂ z hz₀ hzSize γ (Ω z) hGraph hΩGraph hΓnorm hΩnorm' hΓpos hΩpos'
  refine ⟨hRecovered.trans (by simpa using mul_le_mul_of_nonneg_right haS hk),?_,?_,htail.le⟩
  · have h := (norm_add_le _ _).trans (add_le_add hi' (hL₁'.trans
      (mul_le_mul_of_nonneg_left hRecovered hL₁)))
    rw [sub_add_sub_cancel] at h
    refine h.trans ((show a*k+L₁*((2*S*a)*k) = (a+L₁*(2*S*a))*k by ring).le.trans ?_)
    exact (mul_le_mul_of_nonneg_right ha₁ hk).trans_eq (by ring)
  · have h := (norm_add_le _ _).trans (add_le_add hj' (hL₂'.trans
      (mul_le_mul_of_nonneg_left hRecovered hL₂)))
    rw [sub_add_sub_cancel] at h
    refine h.trans ((show a*k+L₂*((2*S*a)*k) = (a+L₂*(2*S*a))*k by ring).le.trans ?_)
    simpa using mul_le_mul_of_nonneg_right ha₂ hk

theorem eventually_smallBootstrap_recovery {α δ ε s radius S d KΩ : ℝ} (hα : α ∈ Ioo 0 2)
    (p : Cutoffs α) (law : EntryLaw α) (hδ : 0 < δ) (hδ₁ : δ < 1/2)
    (hδθ : δ < removalComparisonExponent p.toRemovalCutoff/2) (hε : ε ∈ Ioc 0 1) (hε₂ : ε ≤ δ/2)
    (hs : s ∈ Ioo 0 (α/2)) (hsEq : s = α/2*(1-δ)) (hS : 0 < S) (hd : 0 < d) (hKΩ : 0 < KΩ)
    (W : Set ℂ) (Ω : ℂ → AngularProfilePair) (U : ℂ → AngularProfilePair → AngularProfilePair)
    (hU : IsWeightedAngularUpsilon (α/2) (show 1-α/2+s < 1 by linarith [hs.2]) U)
    (hLip : UniformPositiveAngularLipschitz (show 1-α/2+s < 1 by linarith [hs.2]) ε U)
    (hΩ : ∀ z ∈ W, Ω z ∈ angularWeightedGraphSpace (show 1-α/2+s < 1 by linarith [hs.2]) ∧
      ‖Ω z‖ ≤ KΩ ∧ ∀ a : AngularSegment, d ≤ ((Ω z).1 a).re)
    (hStability : ∀ z ∈ W, 0 < z.im → ∀ F : AngularProfilePair,
      F ∈ angularWeightedGraphSpace (show 1-α/2+s < 1 by linarith [hs.2]) →
      ‖F-Ω z‖ ≤ radius → ‖F-Ω z‖ ≤ S*‖F-U z F‖) :
    let β := α/2
    let hβ : 0 < β := half_pos hα.1
    let hβ₁ : β < 1 := by dsimp [β]; linarith [hα.2]
    ∃ A > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (j : Fin n) (E η : ℝ) (hη : 0 < η), (n:ℝ)^(δ-1/2) ≤ η →
      let z : ℂ := (E:ℂ)+(η:ℂ)*Complex.I
      z ∈ W → ‖z‖ ≤ ε⁻¹ →
      let P := removedLaw p law n
      SmallBootstrapAdmissible hβ hβ₁ hs.1 P j E η hη (Ω z) ε radius →
      let γ := smallAngularMean hβ hβ₁ hs.1 P j E η hη
      let k := (n:ℝ)^(-α*δ/8)
      ‖γ-Ω z‖ ≤ k ∧
      ‖(∫ x, -Complex.I*diagonalResolvent x j E η ∂P)-angularProfileScalarMomentTransform β 1 z (Ω z)‖ ≤ k/2 ∧
      ‖(smallDiagonalSecondMoment P j E η : ℂ)-angularProfileAbsoluteMomentTransform β 2 z (Ω z)‖ ≤ k ∧
      P.real {x | ∃ i : Fin n, A*(Real.log n)^A < ‖diagonalResolvent x i E η‖} ≤
        A*Real.exp (-(Real.log n)^2/A) := by
  have hκ : α*δ/8 < α*δ/4 := by nlinarith only [mul_pos hα.1 hδ]
  simpa only [removedLawAtCutoff_project, show -(α*δ/8) = -α*δ/8 by ring] using
    eventually_smallBootstrap_recovery_at_rate hα p.toRemovalCutoff law hδ hδ₁ hδθ hκ
      hε hε₂ hs hsEq hS hd hKΩ W Ω U hU hLip hΩ hStability

end LevyProbe
