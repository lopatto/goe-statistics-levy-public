module

public import EntryLaw.SmallAlphaOperatorTransfer
public import Limiting.AngularTransformCongruence

/-! Inserting the deterministic weighted operator into the actual finite-matrix residual. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LevyProbe

/-- The positive-domain deterministic realization agrees exactly with the
native frozen Bochner profile for every actual admissible Gaussian sample. -/
theorem stableCavityGaussianUpsilon_eq_weightedUpsilon {α s : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2))
    (U : ℂ → AngularProfilePair → AngularProfilePair)
    (hU : IsWeightedAngularUpsilon (α/2) (show 1-α/2+s < 1 by linarith [hs.2]) U)
    {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η) (x : UpperEntries n)
    (g : {j : Fin n // j ≠ i} → ℝ)
    (hPos : ∀ a : AngularSegment, 0 < ((gaussianAngularMinorProfile hα hs.1 x i E η hη g).1 a).re) :
    stableCavityGaussianUpsilon hα (r := 1-α/2+s) (by linarith [hα.2,hs.1]) (by linarith [hs.1]) i E η hη (g,x) =
      U ((E : ℂ)+(η : ℂ)*Complex.I) (gaussianAngularMinorProfile hα hs.1 x i E η hη g) := by
  let r := 1-α/2+s
  let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
  let Z := gaussianAngularMinorProfile hα hs.1 x i E η hη g
  let A (j : {j : Fin n // j ≠ i}) := rotatedDiagonalResolvent (zeroSites x {i}) j E η hη
  have hz : 0 < z.im := by simpa [z,Complex.mul_im] using hη
  have hr : 0 < r := by dsimp only [r]; linarith [hα.2,hs.1]
  have hr₁ : r < 1 := by dsimp only [r]; linarith [hs.2]
  have hS : 0 < r+α/2-1 := by dsimp only [r]; linarith [hs.1]
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  let W := frozenStableUpsilonProfile hα.1 hα.2 hr hS (stableScale α) n hz A g
  change W = U z Z
  have hZ := gaussianAngularMinorProfile_mem_graph hα hs i E η hη x g
  obtain ⟨hG,hV⟩ := hU z hz Z hZ hPos
  have hW : W ∈ angularWeightedGraphSpace hr₁ :=
    frozenStableUpsilonProfile_mem_graph hα.1 hα.2 hr hr₁ hS (stableScale α) n hz A g
  apply AngularProfileCompatible.ext_value ((mem_angularWeightedGraphSpace_iff hr₁ W).1 hW).1
    ((mem_angularWeightedGraphSpace_iff hr₁ _).1 hG).1
  ext a
  change angularProfileValueEval a W = angularProfileValueEval a (U z Z)
  rw [hV]
  have hA (j : {j : Fin n // j ≠ i}) : (A j : ℂ) = 0 ∨ 0 < (A j : ℂ).re :=
    Or.inr (frozenStableCavityCoefficient_re_pos i (zeroSites x {i}) E η hη j)
  rw [frozenStableUpsilonProfile_value_eq_angularUpsilonTransform hα.1 hα.2 (stableScale_pos hα) hr hS hn hz A hA]
  apply angularUpsilonTransform_congr_firstQuadrant a.property.1 (sub_nonneg.mpr a.property.2)
  intro v hv₁ hv₂
  exact (angularProfileHomogeneousExtension_gaussianAngularMinorProfile hα hs.1 i E η hη x g
    hv₁.le hv₂.le (add_pos hv₁ hv₂)).symm

/-- `psizgammazequation`, given the deterministic weighted integral
realization and Lipschitz bound of `exists_exactWeightedAngularUpsilon`. -/
theorem eventually_smallAlpha_stableAngular_near_Upsilon {α s ε : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) (hε : 0 < ε)
    (p : RemovalCutoff α) (law : EntryLaw α) (U : ℂ → AngularProfilePair → AngularProfilePair)
    (hU : IsWeightedAngularUpsilon (α/2) (show 1-α/2+s < 1 by linarith [hs.2]) U)
    (hLip : UniformPositiveAngularLipschitz (show 1-α/2+s < 1 by linarith [hs.2]) ε U) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (i j : Fin n) (E η : ℝ) (hη : 0 < η), ‖(E : ℂ)+(η : ℂ)*Complex.I‖ ≤ ε⁻¹ →
      (n : ℝ)^(ε-s/α) ≤ η →
      let Q := removedLawAtCutoff p law n
      ε ≤ (∫ x, ((diagonalResolvent x j E η).im)^(α/2) ∂Q) →
      (∫ x, ‖diagonalResolvent x j E η‖^2 ∂Q) ≤ ε⁻¹ →
      let r := 1-α/2+s
      let hr : 0 < r := by dsimp only [r]; linarith [hα.2,hs.1]
      let hS : 0 < r+α/2-1 := by dsimp only [r]; linarith [hs.1]
      let γ := smallAlphaGammaProfile hα hs.1 p law j E η hη
      ‖(∫ x, stableCavityAngularProfile hα hr hS p i E η hη x ∂coupledUpperPairs law n)-
        U ((E : ℂ)+(η : ℂ)*Complex.I) γ‖ ≤ K*(Real.log n)^s/((n : ℝ)^(s/2)*η^(α/2)) := by
  let r := 1-α/2+s
  have hr : 0 < r := by dsimp only [r]; linarith [hα.2,hs.1]
  have hS : 0 < r+α/2-1 := by dsimp only [r]; linarith [hs.1]
  have hB : 0 ≤ Real.Gamma (1-α/2)*2 := mul_nonneg (Real.Gamma_pos_of_pos (by linarith [hα.2])).le zero_le_two
  obtain ⟨K,hK,h⟩ := eventually_gaussianAngularTransform_near_gamma hα hs hε (half_pos hα.1).le hB p law U hLip
    (fun i E η hη => stableCavityGaussianUpsilon hα hr hS i E η hη)
    (fun i E η hη => integrable_stableCavityGaussianUpsilon hα hr hS i E η hη _)
    (fun i E η hη gx => by
      simpa only [mul_assoc,neg_div] using norm_stableCavityGaussianUpsilon_le hα hr hS i E η hη gx)
    (fun i E η hη gx hPos => stableCavityGaussianUpsilon_eq_weightedUpsilon hα hs U hU i E η hη gx.2 gx.1 hPos)
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with n h
  intro i j E η hη hZ hHt Q hLo hUp r' hr' hS' γ
  rw [integral_stableCavityAngularProfile_eq_gaussianUpsilon hα hr' hS' p law i E η hη]
  exact h i j E η hη hZ hHt hLo hUp

end LevyProbe
