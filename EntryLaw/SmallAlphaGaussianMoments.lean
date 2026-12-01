module

public import EntryLaw.SmallAlphaMomentTransform

/-! The scalar and absolute Gaussian transform approximations in Section 8. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LevyProbe

/-- The scalar and absolute parts of `zgammazfunctional` with their literal
Gaussian product laws and the source angular concentration rate. -/
theorem eventually_smallAlpha_gaussianMoments_near_gamma {α s ε q : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) (hε : 0 < ε) (hq : 0 < q)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (i j : Fin n) (E η : ℝ) (hη : 0 < η), ‖(E : ℂ)+(η : ℂ)*Complex.I‖ ≤ ε⁻¹ →
      (n : ℝ)^(ε-s/α) ≤ η →
      let G := Measure.pi (fun _ : {j : Fin n // j ≠ i} => gaussianReal 0 1)
      let Q := removedLawAtCutoff p law n
      ε ≤ (∫ x, ((diagonalResolvent x j E η).im)^(α/2) ∂Q) →
      (∫ x, ‖diagonalResolvent x j E η‖^2 ∂Q) ≤ ε⁻¹ →
      let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
      let γ := smallAlphaGammaProfile hα hs.1 p law j E η hη
      let Z (gx : ({j : Fin n // j ≠ i} → ℝ) × UpperEntries n) := gaussianAngularMinorProfile hα hs.1 gx.2 i E η hη gx.1
      let e := K*(Real.log n)^s/((n : ℝ)^(s/2)*η^(α/2))
      ‖(∫ gx, angularProfileScalarMomentTransform (α/2) q z (Z gx) ∂G.prod Q)-
         angularProfileScalarMomentTransform (α/2) q z γ‖ ≤ e ∧
      ‖(∫ gx, angularProfileAbsoluteMomentTransform (α/2) q z (Z gx) ∂G.prod Q)-
         angularProfileAbsoluteMomentTransform (α/2) q z γ‖ ≤ e := by
  let β := α/2
  let U₁ := angularProfileScalarMomentTransform β q
  let U₂ := angularProfileAbsoluteMomentTransform β q
  let r := 1-β+s
  have hr₁ : r < 1 := by dsimp only [r,β]; linarith [hs.2]
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp only [β]; linarith [hα.2]
  let B := angularAbsoluteMomentCap q
  have hB : 0 ≤ B := angularAbsoluteMomentCap_nonneg hq
  let F (U : ℂ → AngularProfilePair → ℂ) {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η)
      (gx : ({j : Fin n // j ≠ i} → ℝ) × UpperEntries n) :=
    U ((E : ℂ)+(η : ℂ)*Complex.I) (gaussianAngularMinorProfile hα hs.1 gx.2 i E η hη gx.1)
  have hCap₁ {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η) gx : ‖F U₁ i E η hη gx‖ ≤ 1*η^(-q) := by
    let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
    let Z := gaussianAngularMinorProfile hα hs.1 gx.2 i E η hη gx.1
    have hIm : z.im = η := by simp [z,Complex.mul_im]
    have hz : 0 < z.im := hIm ▸ hη
    change ‖scalarMomentTransform β q z (Z.1 ⟨1,zero_le_one,le_refl _⟩)‖ ≤ _
    rw [one_mul,← hIm]
    exact norm_scalarMomentTransform_le_height hq hz
      (gaussianAngularMinorProfile_re_nonneg hα hs.1 i E η hη gx.2 gx.1 _)
  have hCap₂ {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η) gx : ‖F U₂ i E η hη gx‖ ≤ B*η^(-q) := by
    let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
    have hIm : z.im = η := by simp [z,Complex.mul_im]
    have hz : 0 < z.im := hIm ▸ hη
    simpa only [hIm] using norm_angularProfileAbsoluteMomentTransform_le_height hβ.le hq z hz _
      (gaussianAngularMinorProfile_re_nonneg hα hs.1 i E η hη gx.2 gx.1)
  have hI₁ {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η) : Integrable (F U₁ i E η hη)
      ((Measure.pi (fun _ : {j : Fin n // j ≠ i} => gaussianReal 0 1)).prod (removedLawAtCutoff p law n)) :=
    (integrable_const (1*η^(-q))).mono'
      (stronglyMeasurable_angularProfileScalarMomentTransform β q _
        (stronglyMeasurable_gaussianAngularMinorProfile hα hs.1 i E η hη)).aestronglyMeasurable
      (ae_of_all _ (hCap₁ i E η hη))
  have hI₂ {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η) : Integrable (F U₂ i E η hη)
      ((Measure.pi (fun _ : {j : Fin n // j ≠ i} => gaussianReal 0 1)).prod (removedLawAtCutoff p law n)) :=
    (integrable_const (B*η^(-q))).mono'
      (stronglyMeasurable_angularProfileAbsoluteMomentTransform β q _
        (stronglyMeasurable_gaussianAngularMinorProfile hα hs.1 i E η hη)).aestronglyMeasurable
      (ae_of_all _ (hCap₂ i E η hη))
  obtain ⟨K₁,hK₁,h₁⟩ := eventually_gaussianAngularTransform_near_gamma hα hs hε hq.le zero_le_one p law
    U₁ (uniformPositiveAngularLipschitz_scalarMoment hβ hq hr₁) (F U₁) hI₁ hCap₁ (fun _ _ _ _ _ _ => rfl)
  obtain ⟨K₂,hK₂,h₂⟩ := eventually_gaussianAngularTransform_near_gamma hα hs hε hq.le hB p law
    U₂ (uniformPositiveAngularLipschitz_absoluteMoment hβ hβ₁.le hq hr₁) (F U₂) hI₂ hCap₂ (fun _ _ _ _ _ _ => rfl)
  let K := max K₁ K₂
  have hK : 0 < K := hK₁.trans_le (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  filter_upwards [h₁,h₂] with n h₁ h₂
  intro i j E η hη hHt hHeight G Q hLo hUp z γ Z e
  have hLog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (Nat.succ_le_iff.mpr (Nat.zero_lt_of_lt i.isLt)))
  have hDenom : 0 ≤ (n:ℝ)^(s/2)*η^(α/2) := by positivity
  have hScale (c : ℝ) (hc : c ≤ K) : c*(Real.log n)^s/((n:ℝ)^(s/2)*η^(α/2)) ≤ e :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hLog _)) hDenom
  exact ⟨(h₁ i j E η hη hHt hHeight hLo hUp).trans (hScale K₁ (le_max_left _ _)),
    (h₂ i j E η hη hHt hHeight hLo hUp).trans (hScale K₂ (le_max_right _ _))⟩

end LevyProbe
