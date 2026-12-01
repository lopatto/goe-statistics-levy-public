module

public import EntryLaw.SmallAlphaWeightedResidual

/-! Assembly of the three weighted errors into the manuscript's finite residual. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LevyProbe

/-- The finite expected angular profile is exactly the full single-site Schur
inverse moment on the original coupled array. -/
theorem smallAlphaGammaProfile_eq_integral_fullInverse {α s : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : 0 < s) (p : RemovalCutoff α) (law : EntryLaw α)
    {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    let β := α/2
    let r := 1-β+s
    let hβ₁ : β < 1 := by dsimp only [β]; linarith [hα.2]
    let hr : 0 < r := by dsimp only [r,β]; linarith [hα.2]
    let hS : 0 < r+β-1 := by dsimp only [r]; linarith
    let Λ := singleCavityInverseProfiles p i E η hη (half_pos hα.1) hβ₁ hr hS
    smallAlphaGammaProfile hα hs p law i E η hη =
      Real.Gamma (1-β) • ∫ x, (Λ x).2.2 ∂coupledUpperPairs law n := by
  intro β r hβ₁ hr hS Λ
  let Q := removedLawAtCutoff p law n
  let P := coupledUpperPairs law n
  let C (x : UpperEntries n) := cavityAngularPower (half_pos hα.1) hβ₁ hs (rotatedDiagonalResolvent x i E η hη)
  let f : (UpperIndex n → ℝ × ℝ) → UpperEntries n := removedFromPairs p
  have hMap : P.map f = Q := map_coupledUpperPairs_removed p law n
  have hI : Integrable C Q := integrable_cavityAngularPower_diagonal (half_pos hα.1) hβ₁ hs Q i E η hη
  have hM : AEStronglyMeasurable C (P.map f) := hMap.symm ▸ hI.aestronglyMeasurable
  have hF (x : UpperIndex n → ℝ × ℝ) : C (f x) = (Λ x).2.2 := by
    change angularWeightedProfilePair (half_pos hα.1) hβ₁ hr hS
      (rotatedDiagonalResolvent (f x) i E η hη) = angularWeightedProfilePair (half_pos hα.1) hβ₁ hr hS
      (angularReciprocal (singleCavityDenominators p i E η x).2.2 _)
    congr 1
    apply Subtype.ext
    change -Complex.I*diagonalResolvent (f x) i E η = ((singleCavityDenominators p i E η x).2.2)⁻¹
    simp only [f,singleCavityDenominators,activeRemovedCavitySum_empty_eq _ _ _ _ _ hη.ne',
      activePivotError_empty_eq _ _ _ _ hη.ne',negI_mul_diagonalResolvent_eq_cavityDenominator_inv _ _ _ _ hη.ne']
  change Real.Gamma (1-β) • (∫ y, C y ∂Q) = _
  rw [← hMap,integral_map (measurable_removedFromPairs p n).aemeasurable hM]
  congr 1
  exact integral_congr_ae (ae_of_all _ hF)

/-- Normalize the stable-replacement Bochner mean in the same convention as
both preceding weighted cavity estimates. -/
theorem integral_stableCavityAngularProfile_eq_inverseMean {α r : ℝ}
    (hα : α ∈ Ioo 0 2) (hr : 0 < r) (hs : 0 < r+α/2-1) (p : RemovalCutoff α) (law : EntryLaw α)
    {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    (∫ x, stableCavityAngularProfile hα hr hs p i E η hη x ∂coupledUpperPairs law n) =
      Real.Gamma (1-α/2) • ∫ x, (singleCavityInverseProfiles p i E η hη (half_pos hα.1)
        (by linarith [hα.2]) hr hs x).2.1 ∂coupledUpperPairs law n := by
  let F (x : UpperIndex n → ℝ × ℝ) := (singleCavityInverseProfiles p i E η hη (half_pos hα.1)
    (by linarith [hα.2]) hr hs x).2.1
  let Γ := Real.Gamma (1-α/2)
  change (∫ x, (Γ : ℂ) • F x ∂coupledUpperPairs law n) = Γ • (∫ x, F x ∂coupledUpperPairs law n)
  simp_rw [ofReal_smul_angularProfilePair]
  exact integral_smul Γ F

/-- The finite residual consists of the full-to-diagonal comparison, the
stable replacement, and the Gaussian transform error with the original exponents. -/
theorem eventually_smallAlpha_weightedResidual {α s ε : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) (hε : ε ∈ Ioc 0 1)
    (p : RemovalCutoff α) (law : EntryLaw α) (U : ℂ → AngularProfilePair → AngularProfilePair)
    (hU : IsWeightedAngularUpsilon (α/2) (show 1-α/2+s < 1 by linarith [hs.2]) U)
    (hLip : UniformPositiveAngularLipschitz (show 1-α/2+s < 1 by linarith [hs.2]) ε U) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (j : Fin n) (E η : ℝ) (hη : 0 < η), ‖(E : ℂ)+(η : ℂ)*Complex.I‖ ≤ ε⁻¹ →
      (n : ℝ)^(ε-s/α) ≤ η →
      let Q := removedLawAtCutoff p law n
      ε ≤ (∫ x, ((diagonalResolvent x j E η).im)^(α/2) ∂Q) →
      (∫ x, ‖diagonalResolvent x j E η‖^2 ∂Q) ≤ ε⁻¹ →
      let γ := smallAlphaGammaProfile hα hs.1 p law j E η hη
      ‖γ-U ((E : ℂ)+(η : ℂ)*Complex.I) γ‖ ≤ K*(Real.log n)^K *
        (((n : ℝ)*η^2)^(-α/8)+(n : ℝ)^(-removalComparisonExponent p)+1/((n : ℝ)^(s/2)*η^(α/2))) := by
  obtain ⟨C,hC,hComp⟩ := eventually_smallAlpha_angular_cavity_moments hα hs hε p law
  obtain ⟨D,hD,hG⟩ := eventually_smallAlpha_stableAngular_near_Upsilon hα hs hε.1 p law U hU hLip
  let K := max (max C D) s
  have hCK : C ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hDK : D ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hSK : s ≤ K := le_max_right _ _
  have hK : 0 < K := hC.trans_le hCK
  let β := α/2
  let r := 1-β+s
  have hβ₁ : β < 1 := by dsimp only [β]; linarith [hα.2]
  have hr : 0 < r := by dsimp only [r,β]; linarith [hα.2,hs.1]
  have hS : 0 < r+β-1 := by dsimp only [r]; linarith [hs.1]
  refine ⟨K,hK,?_⟩
  filter_upwards [hComp,hG,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hComp hG hLog
  intro j E η hη hZ hHeight Q hLo hUp γ
  let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
  let Γ := Real.Gamma (1-β)
  let P := coupledUpperPairs law n
  let Λ := singleCavityInverseProfiles p j E η hη (half_pos hα.1) hβ₁ hr hS
  let θ := removalComparisonExponent p
  let A := Γ • ∫ x, (Λ x).1 ∂P
  let B := Γ • ∫ x, (Λ x).2.1 ∂P
  let R₁ := ((n : ℝ)*η^2)^(-α/8)
  let R₂ := (n : ℝ)^(-θ)
  let R₃ := 1/((n : ℝ)^(s/2)*η^(α/2))
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hηZ : η ≤ ‖z‖ := by simpa [z,Complex.mul_im] using Complex.im_le_norm z
  have hHt : η ≤ ε⁻¹ := hηZ.trans hZ
  have hγ : γ = Γ • ∫ x, (Λ x).2.2 ∂P := smallAlphaGammaProfile_eq_integral_fullInverse hα hs.1 p law j E η hη
  have hB : B = ∫ x, stableCavityAngularProfile hα hr hS p j E η hη x ∂P :=
    (integral_stableCavityAngularProfile_eq_inverseMean hα hr hS p law j E η hη).symm
  obtain ⟨h1,h2⟩ := hComp j j E η hη hHt hHeight hLo hUp
  have hAB₁ : ‖γ-A‖ ≤ C*(Real.log n)^C*R₁ := by
    rw [hγ]
    change ‖Γ • (∫ x, (Λ x).2.2 ∂P)-Γ • (∫ x, (Λ x).1 ∂P)‖ ≤ _
    have hEq := congrArg (fun v : AngularProfilePair => ‖v‖)
      (smul_sub Γ (∫ x, (Λ x).2.2 ∂P) (∫ x, (Λ x).1 ∂P))
    exact hEq ▸ h1
  have hAB₂ : ‖A-B‖ ≤ C*(Real.log n)^C*R₂ := by
    have hθ := removalComparisonExponent_pos hα p
    have hθ' : 0 < θ := hθ
    have hPow : (n : ℝ)^(-4*θ) ≤ R₂ := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
      (show -4*θ ≤ -θ by linarith)
    change ‖Γ • (∫ x, (Λ x).1 ∂P)-Γ • (∫ x, (Λ x).2.1 ∂P)‖ ≤ _
    have hEq := congrArg (fun v : AngularProfilePair => ‖v‖)
      (smul_sub Γ (∫ x, (Λ x).1 ∂P) (∫ x, (Λ x).2.1 ∂P))
    exact hEq ▸ h2.trans (mul_le_mul_of_nonneg_left hPow (by positivity))
  have hAB₃ : ‖B-U z γ‖ ≤ D*(Real.log n)^s*R₃ := by
    rw [hB]
    exact (hG j j E η hη hZ hHeight hLo hUp).trans_eq (by dsimp only [R₃]; ring)
  have hLog' : 1 ≤ Real.log n := hLog
  have hScale {a b v : ℝ} (ha : a ≤ K) (hb : b ≤ K) (hv : 0 ≤ v) :
      a*(Real.log n)^b*v ≤ K*(Real.log n)^K*v :=
    mul_le_mul_of_nonneg_right (mul_le_mul ha (Real.rpow_le_rpow_of_exponent_le hLog' hb)
      (Real.rpow_nonneg (zero_le_one.trans hLog') _) hK.le) hv
  calc
    _ = ‖(γ-A)+(A-B)+(B-U z γ)‖ := by congr 1; abel
    _ ≤ ‖γ-A‖+‖A-B‖+‖B-U z γ‖ := (norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ K*(Real.log n)^K*R₁+K*(Real.log n)^K*R₂+K*(Real.log n)^K*R₃ := by
      exact add_le_add (add_le_add (hAB₁.trans (hScale hCK hCK (by dsimp only [R₁]; positivity)))
        (hAB₂.trans (hScale hCK hCK (by dsimp only [R₂]; positivity))))
        (hAB₃.trans (hScale hDK hSK (by dsimp only [R₃]; positivity)))
    _ = _ := by change _ = K*(Real.log n)^K*(R₁+R₂+R₃); ring

end LevyProbe
