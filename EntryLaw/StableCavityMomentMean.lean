module

public import EntryLaw.SmallAlphaMomentTransform

/-! Exact scalar and absolute moment identities on the same Gaussian product as `zgamma`. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace LevyProbe

private theorem integral_frozen_minor_product_transport {G V : Type*}
    [MeasurableSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {n : ℕ} (gLaw : Measure G) [IsProbabilityMeasure gLaw]
    (qLaw : Measure (UpperEntries n)) [IsProbabilityMeasure qLaw] (i : Fin n)
    (F : G × UpperEntries n → V) (hF : StronglyMeasurable F)
    (hI : Integrable (fun gx : G × UpperEntries n => F (gx.1,zeroSites gx.2 {i})) (gLaw.prod qLaw)) :
    (∫ m, ∫ g, F (g,m) ∂gLaw ∂qLaw.map (fun x => zeroSites x {i})) =
      ∫ gx, F (gx.1,zeroSites gx.2 {i}) ∂gLaw.prod qLaw := by
  have hSlice : StronglyMeasurable (fun m => ∫ g, F (g,m) ∂gLaw) := hF.prod_swap.integral_prod_right'
  rw [integral_map (measurable_zeroSites {i}).aemeasurable hSlice.aestronglyMeasurable]
  exact (integral_prod_symm _ hI).symm

/-- `momentsi` on the exact Gaussian product used by concentration, with the
same weighted graph argument for the scalar and absolute transforms. -/
theorem integral_coupledStableCavity_moments_eq_gaussianProfile {α s q : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : 0 < s) (hq : 0 < q) (p : RemovalCutoff α) (law : EntryLaw α)
    {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    let P := coupledUpperPairs law n
    let G := Measure.pi (fun _ : {j : Fin n // j ≠ i} => gaussianReal 0 1)
    let Q := removedLawAtCutoff p law n
    let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
    let Z (gx : ({j : Fin n // j ≠ i} → ℝ) × UpperEntries n) := gaussianAngularMinorProfile hα hs gx.2 i E η hη gx.1
    let F (x : UpperIndex n → ℝ × ℝ) := cavityDenominator E η (stableDiagonalCavitySum p x i E η)
    (∫ x, (F x)^((-q : ℝ) : ℂ) ∂P) =
       (∫ gx, angularProfileScalarMomentTransform (α/2) q z (Z gx) ∂G.prod Q) ∧
    (∫ x, ((‖F x‖^(-q) : ℝ) : ℂ) ∂P) =
       (∫ gx, angularProfileAbsoluteMomentTransform (α/2) q z (Z gx) ∂G.prod Q) := by
  intro P G Q z Z F
  let J := {j : Fin n // j ≠ i}
  let Ω := (J → ℝ) × UpperEntries n
  let β := α/2
  let r := 1-β+s
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp only [β]; linarith [hα.2]
  have hr : 0 < r := by dsimp only [r]; linarith
  have hS : 0 < r+β-1 := by dsimp only [r]; linarith
  have hz : 0 < z.im := by simpa [z,Complex.mul_im] using hη
  let A (x : UpperEntries n) (j : J) := rotatedDiagonalResolvent x j E η hη
  let Z₀ (gx : Ω) := normalizedGaussianAngularProfilePair hα.1 hβ₁ hr hS n (A gx.2) gx.1
  let W₁ (gx : Ω) := angularProfileScalarMomentTransform β q z (Z₀ gx)
  let W₂ (gx : Ω) := angularProfileAbsoluteMomentTransform β q z (Z₀ gx)
  have hM : StronglyMeasurable Z₀ := by
    apply stronglyMeasurable_normalizedGaussianAngularProfilePair _ _ _ _ n _ measurable_fst
    exact Measurable.of_eval fun j => (measurable_rotatedDiagonalResolvent j.val E η hη).comp measurable_snd
  have hW₁ : StronglyMeasurable W₁ := stronglyMeasurable_angularProfileScalarMomentTransform β q z hM
  have hW₂ : StronglyMeasurable W₂ := stronglyMeasurable_angularProfileAbsoluteMomentTransform β q z hM
  have hZ : StronglyMeasurable Z := stronglyMeasurable_gaussianAngularMinorProfile hα hs i E η hη
  have hP (gx : Ω) := gaussianAngularMinorProfile_re_nonneg hα hs i E η hη gx.2 gx.1
  have hI₁ : Integrable (fun gx : Ω => W₁ (gx.1,zeroSites gx.2 {i})) (G.prod Q) :=
    integrable_angularProfileScalarMomentTransform (G.prod Q) hq z hz hZ hP
  have hI₂ : Integrable (fun gx : Ω => W₂ (gx.1,zeroSites gx.2 {i})) (G.prod Q) :=
    integrable_angularProfileAbsoluteMomentTransform (G.prod Q) hβ.le hq z hz hZ hP
  have hZE (gx : Ω) {u : ℂ} (h₁ : 0 ≤ u.re) (h₂ : 0 ≤ u.im) (h₃ : 0 < u.re+u.im) :
      angularProfileHomogeneousExtension β (Z₀ gx) u = stableRowGaussianArgument α (stableScale α) n
        (fun j => angularPairing (frozenStableCavityCoefficient i gx.2 E η j) u) gx.1 :=
    angularProfileHomogeneousExtension_normalizedGaussianAngularProfilePair hα.1 hβ₁ hr hS n (A gx.2) gx.1 h₁ h₂ h₃
  have hSc (gx : Ω) : W₁ gx = (Real.Gamma q : ℂ)⁻¹ * laplaceMoment β (q-1) z
         (stableRowLaplaceInput α (stableScale α) n (frozenStableCavityCoefficient i gx.2 E η) gx.1) := by
    unfold W₁ angularProfileScalarMomentTransform
    rw [scalarMomentTransform_eq_laplaceMoment hβ₁,← angularProfileHomogeneousExtension_one β (Z₀ gx),
      hZE gx (u := 1) (by simp) (by simp) (by simp)]
    simp only [stableRowLaplaceInput,angularPairing,Complex.one_re,Complex.one_im,Complex.ofReal_one,
      Complex.ofReal_zero,mul_one,mul_zero,add_zero]
    rfl
  have hAb (gx : Ω) : W₂ gx = angularAbsoluteMomentTransform β q z
      (fun u => stableRowGaussianArgument α (stableScale α) n
        (fun j => angularPairing (frozenStableCavityCoefficient i gx.2 E η j) u) gx.1) := by
    unfold W₂ angularProfileAbsoluteMomentTransform
    exact angularAbsMomentTransform_congr_firstQuadrant fun u hu hu' => hZE gx hu.le hu'.le (add_pos hu hu')
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  obtain ⟨h₁,h₂⟩ := integral_coupledStableCavity_moments_eq_gaussian hα p law hn i E η hη hq
  constructor
  · change (∫ x, (F x)^((-q : ℝ) : ℂ) ∂P) = (∫ gx : Ω, W₁ (gx.1,zeroSites gx.2 {i}) ∂G.prod Q)
    rw [← integral_frozen_minor_product_transport G Q i W₁ hW₁ hI₁]
    simp_rw [hSc,integral_const_mul]
    exact h₁
  · change (∫ x, ((‖F x‖^(-q) : ℝ) : ℂ) ∂P) = (∫ gx : Ω, W₂ (gx.1,zeroSites gx.2 {i}) ∂G.prod Q)
    rw [← integral_frozen_minor_product_transport G Q i W₂ hW₂ hI₂]
    simp_rw [hAb]
    exact h₂

end LevyProbe
