module

public import EntryLaw.SmallAlphaMomentTheorem
public import Limiting.WeightedAngularUpsilon

/-! The native finite small-energy estimate with the manuscript's angular integral. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LevyProbe

/-- A weighted graph realization of the manuscript's angular integral. -/
def sourceWeightedUpsilon {α s : ℝ} (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) :
    ℂ → AngularProfilePair → AngularProfilePair :=
  (exists_exactWeightedAngularUpsilon (β := α/2) (r := 1-α/2+s)
    (half_pos hα.1) (by linarith [hα.2]) (by linarith [hα.2,hs.1])
    (by linarith [hs.2])).choose

theorem sourceWeightedUpsilon_spec {α s : ℝ} (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) :
    IsWeightedAngularUpsilon (α/2) (show 1-α/2+s < 1 by linarith [hs.2]) (sourceWeightedUpsilon hα hs) ∧
      ∀ ε, UniformPositiveAngularLipschitz (show 1-α/2+s < 1 by linarith [hs.2]) ε
        (sourceWeightedUpsilon hα hs) :=
  (exists_exactWeightedAngularUpsilon (β := α/2) (r := 1-α/2+s)
    (half_pos hα.1) (by linarith [hα.2]) (by linarith [hα.2,hs.1])
    (by linarith [hs.2])).choose_spec

/-- `sspzrrpzgamma` for the standalone removal cutoff, with the actual angular transform
with no further hypotheses on the angular operator. -/
theorem eventually_smallAlpha_exactApproximateFixedPoint {α s ε q : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) (hε : ε ∈ Ioc 0 1) (hq : 0 < q)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (j : Fin n) (E η : ℝ) (hη : 0 < η), ‖(E : ℂ)+(η : ℂ)*Complex.I‖ ≤ ε⁻¹ →
      (n : ℝ)^(ε-s/α) ≤ η →
      let Q := removedLawAtCutoff p law n
      ε ≤ (∫ x, ((diagonalResolvent x j E η).im)^(α/2) ∂Q) →
      (∫ x, ‖diagonalResolvent x j E η‖^2 ∂Q) ≤ ε⁻¹ →
      let β := α/2
      let r := 1-β+s
      let γ := smallAlphaGammaProfile hα hs.1 p law j E η hη
      let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
      let I := ∫ x, (-Complex.I*diagonalResolvent x j E η)^(q:ℂ) ∂Q
      let J := ∫ x, ‖diagonalResolvent x j E η‖^q ∂Q
      let e := K*(Real.log n)^K * (((n : ℝ)*η^2)^(-α/8)+(n : ℝ)^(-removalComparisonExponent p)+
        1/((n : ℝ)^(s/2)*η^(α/2)))
      angularArcWeightedNorm β r (γ-sourceWeightedUpsilon hα hs z γ) ≤ e ∧
      ‖I-angularProfileScalarMomentTransform β q z γ‖ ≤ e ∧
      ‖(J : ℂ)-angularProfileAbsoluteMomentTransform β q z γ‖ ≤ e ∧
      K⁻¹ ≤ sInf (range fun u : AngularUnitArc => (angularArcProfileComponents β r γ u).1.re) ∧
      Q.real {x | ∃ i : Fin n, K*(Real.log n)^K < ‖diagonalResolvent x i E η‖} <
        K*Real.exp (-(Real.log n)^2/K) :=
  eventually_smallAlpha_approximateFixedPoint hα hs hε hq p law (sourceWeightedUpsilon hα hs)
    (sourceWeightedUpsilon_spec hα hs).1 ((sourceWeightedUpsilon_spec hα hs).2 ε)

/-- `zgammazfunctional`: the actual frozen minor supplies the angular and
both scalar moment estimates with a common constant and the original error. -/
theorem eventually_smallAlpha_exactCavityTransforms {α s ε q : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) (hε : 0 < ε) (hq : 0 < q)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (i j : Fin n) (E η : ℝ) (hη : 0 < η), ‖(E : ℂ)+(η : ℂ)*Complex.I‖ ≤ ε⁻¹ →
      (n : ℝ)^(ε-s/α) ≤ η →
      let G := Measure.pi (fun _ : {j : Fin n // j ≠ i} => gaussianReal 0 1)
      let Q := removedLawAtCutoff p law n
      ε ≤ (∫ x, ((diagonalResolvent x j E η).im)^(α/2) ∂Q) →
      (∫ x, ‖diagonalResolvent x j E η‖^2 ∂Q) ≤ ε⁻¹ →
      let β := α/2
      let r := 1-β+s
      let hr : 0 < r := by dsimp only [r,β]; linarith [hα.2,hs.1]
      let hS : 0 < r+β-1 := by dsimp only [r]; linarith [hs.1]
      let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
      let γ := smallAlphaGammaProfile hα hs.1 p law j E η hη
      let ψ := ∫ x, stableCavityAngularProfile hα hr hS p i E η hη x ∂coupledUpperPairs law n
      let Z (gx : ({j : Fin n // j ≠ i} → ℝ) × UpperEntries n) :=
        gaussianAngularMinorProfile hα hs.1 gx.2 i E η hη gx.1
      let e := K*(Real.log n)^s/((n : ℝ)^(s/2)*η^β)
      angularArcWeightedNorm β r (ψ-sourceWeightedUpsilon hα hs z γ) ≤ e ∧
      ‖(∫ gx, angularProfileScalarMomentTransform β q z (Z gx) ∂G.prod Q)-
         angularProfileScalarMomentTransform β q z γ‖ +
      ‖(∫ gx, angularProfileAbsoluteMomentTransform β q z (Z gx) ∂G.prod Q)-
         angularProfileAbsoluteMomentTransform β q z γ‖ ≤ e := by
  obtain ⟨A,hA,hAng⟩ := eventually_smallAlpha_stableAngular_near_Upsilon hα hs hε p law
    (sourceWeightedUpsilon hα hs) (sourceWeightedUpsilon_spec hα hs).1 ((sourceWeightedUpsilon_spec hα hs).2 ε)
  obtain ⟨B,hB,hScal⟩ := eventually_smallAlpha_gaussianMoments_near_gamma hα hs hε hq p law
  let K := max (12*A) (2*B)
  refine ⟨K,(mul_pos (by norm_num) hA).trans_le (le_max_left _ _),?_⟩
  filter_upwards [hAng,hScal] with n hAng hScal
  intro i j E η hη hZ hHeight G Q hLo hUp β r hr hS z γ ψ Z e
  let v := (Real.log n)^s/((n:ℝ)^(s/2)*η^β)
  have hv : 0 ≤ v := div_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hη.le _))
  have hvEq (a : ℝ) : a*v = a*(Real.log n)^s/((n:ℝ)^(s/2)*η^β) := (mul_div_assoc _ _ _).symm
  change angularArcWeightedNorm β r (ψ-sourceWeightedUpsilon hα hs z γ) ≤ e ∧ _
  dsimp only [e]
  rw [← hvEq K]
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp [β]; linarith [hα.2]
  obtain ⟨hI,hJ⟩ := hScal i j E η hη hZ hHeight hLo hUp
  change _ ≤ B*(Real.log n)^s/((n:ℝ)^(s/2)*η^β) at hI hJ
  rw [← hvEq B] at hI hJ
  constructor
  · have h := hAng i j E η hη hZ hHeight hLo hUp
    change ‖ψ-sourceWeightedUpsilon hα hs z γ‖ ≤ A*(Real.log n)^s/((n:ℝ)^(s/2)*η^β) at h
    rw [← hvEq A] at h
    calc
      _ ≤ 12*‖ψ-sourceWeightedUpsilon hα hs z γ‖ :=
        angularArcWeightedNorm_le hβ.le hβ₁.le hr.le hS.le (by dsimp [r,β]; linarith [hs.2,hα.2]) _
      _ ≤ 12*(A*v) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = (12*A)*v := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hv
  · calc
      _ ≤ B*v+B*v := add_le_add hI hJ
      _ = (2*B)*v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hv

end LevyProbe
