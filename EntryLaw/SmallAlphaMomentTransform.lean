module

public import EntryLaw.SmallAlphaOperatorTransfer
public import Limiting.AngularTransformCongruence
public import Limiting.MomentTransformBounds

/-! Exact scalar and absolute moment transforms on the finite angular profiles. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- The scalar transform evaluated at the real direction. -/
def angularProfileScalarMomentTransform (β q : ℝ) (z : ℂ) (F : AngularProfilePair) : ℂ :=
  scalarMomentTransform β q z (F.1 ⟨1,zero_le_one,le_refl _⟩)

/-- The absolute-moment transform on the homogeneous extension of the profile. -/
def angularProfileAbsoluteMomentTransform (β q : ℝ) (z : ℂ) (F : AngularProfilePair) : ℂ :=
  angularAbsoluteMomentTransform β q z (angularProfileHomogeneousExtension β F)

theorem stronglyMeasurable_angularProfileScalarMomentTransform {Ω : Type*} [MeasurableSpace Ω]
    (β q : ℝ) (z : ℂ) {F : Ω → AngularProfilePair} (hF : StronglyMeasurable F) :
    StronglyMeasurable (fun x => angularProfileScalarMomentTransform β q z (F x)) := by
  let a : AngularSegment := ⟨1,zero_le_one,le_refl _⟩
  have hE := (angularProfileValueEval a).continuous.comp_stronglyMeasurable hF
  exact ((measurable_dampedMomentIntegral β q).comp
    (measurable_const.prodMk hE.measurable)).stronglyMeasurable.const_smul (Real.Gamma q : ℂ)⁻¹

private theorem measurable_angularRay : Measurable angularRay := by
  unfold angularRay
  fun_prop

theorem stronglyMeasurable_angularProfileAbsoluteMomentTransform {Ω : Type*} [MeasurableSpace Ω]
    (β q : ℝ) (z : ℂ) {F : Ω → AngularProfilePair} (hF : StronglyMeasurable F) :
    StronglyMeasurable (fun x => angularProfileAbsoluteMomentTransform β q z (F x)) := by
  have hV : Measurable (fun v : Ω × ℝ => angularProfileHomogeneousExtension β (F v.1) (angularRay v.2)) :=
    (stronglyMeasurable_angularProfileHomogeneousExtension β hF.comp_fst
      (measurable_angularRay.comp measurable_snd)).measurable
  have hR : Measurable (fun v : Ω × ℝ => angularPairing (-Complex.I*z) (angularRay v.2)) := by
    unfold angularPairing angularRay
    fun_prop
  have hK := (measurable_dampedMomentIntegral β q).comp (hR.prodMk hV)
  have hW : Measurable (fun v : Ω × ℝ => (angularMomentWeight q v.2 : ℂ)) := by
    apply Complex.continuous_ofReal.measurable.comp
    apply (measurable_rpow_const _).comp
    fun_prop
  have hM := (hW.mul hK).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioo (0:ℝ) (Real.pi/2)))
  exact hM.const_smul (angularMomentCoefficient q : ℂ)

/-- Exact positive-domain Lipschitz estimate for the scalar profile moment. -/
theorem uniformPositiveAngularLipschitz_scalarMoment {β q r ε : ℝ}
    (hβ : 0 < β) (hq : 0 < q) (hr : r < 1) :
    UniformPositiveAngularLipschitz hr ε (angularProfileScalarMomentTransform β q) := by
  intro d K hd _
  let A := (Real.Gamma q)⁻¹ * (∫ t in Ioi (0:ℝ), t^(q+β-1)*Real.exp (-(d*t^β)))
  refine ⟨max 0 A,le_max_left _ _,?_⟩
  intro z hz _ F G _ _ _ _ hF hG
  let a : AngularSegment := ⟨1,zero_le_one,le_refl _⟩
  have hVal : ‖F.1 a-G.1 a‖ ≤ ‖F-G‖ := ((F-G).1.norm_coe_le_norm a).trans (le_max_left _ _)
  exact (norm_scalarMomentTransform_sub_le hβ hq hd hz.le (hF a) (hG a)).trans
    (mul_le_mul (le_max_right _ _) hVal (norm_nonneg _) (le_max_left _ _))

private theorem measurable_profile_extension_ray (β : ℝ) (F : AngularProfilePair) :
    Measurable (fun θ : ℝ => angularProfileHomogeneousExtension β F (angularRay θ)) :=
  (stronglyMeasurable_angularProfileHomogeneousExtension β stronglyMeasurable_const measurable_angularRay).measurable

/-- Exact positive-domain Lipschitz estimate for the absolute profile moment. -/
theorem uniformPositiveAngularLipschitz_absoluteMoment {β q r ε : ℝ}
    (hβ : 0 < β) (hβ₁ : β ≤ 1) (hq : 0 < q) (hr : r < 1) :
    UniformPositiveAngularLipschitz hr ε (angularProfileAbsoluteMomentTransform β q) := by
  intro d K hd _
  let A := angularMomentCoefficient q * (∫ θ in Ioo (0:ℝ) (Real.pi/2), angularMomentWeight q θ) *
    (∫ t in Ioi (0:ℝ), t^(q+β-1)*Real.exp (-(d*t^β)))
  refine ⟨2*max 0 A,mul_nonneg zero_le_two (le_max_left _ _),?_⟩
  intro z hz _ F G _ _ _ _ hF hG
  have h := norm_angularAbsoluteMomentTransform_sub_le (D := 2*‖F-G‖) hβ hq hd hz.le
    (measurable_profile_extension_ray β F) (measurable_profile_extension_ray β G) ?_
  · refine h.trans ?_
    change A*(2*‖F-G‖) ≤ 2*max 0 A*‖F-G‖
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg zero_le_two (norm_nonneg _))).trans_eq (by ring)
  · intro θ hθ
    let u := angularRayAsUnitArc hθ
    exact ⟨lower_re_angularProfileHomogeneousExtension_of_arc hβ.le hd.le F hF u,
      lower_re_angularProfileHomogeneousExtension_of_arc hβ.le hd.le G hG u,
      norm_angularProfileHomogeneousExtension_sub_le_of_arc hβ.le hβ₁ F G u⟩

/-- The constant in the uniform height cap for the absolute moment. -/
def angularAbsoluteMomentCap (q : ℝ) : ℝ :=
  angularMomentCoefficient q * (∫ θ in Ioo (0:ℝ) (Real.pi/2), angularMomentWeight q θ) * Real.Gamma q

theorem angularAbsoluteMomentCap_nonneg {q : ℝ} (hq : 0 < q) : 0 ≤ angularAbsoluteMomentCap q := by
  unfold angularAbsoluteMomentCap
  apply mul_nonneg _ (Real.Gamma_pos_of_pos hq).le
  apply mul_nonneg (by unfold angularMomentCoefficient; positivity)
  exact setIntegral_nonneg measurableSet_Ioo fun θ hθ => Real.rpow_nonneg
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])).le _

theorem norm_angularProfileAbsoluteMomentTransform_le_height {β q : ℝ} (hβ : 0 ≤ β) (hq : 0 < q)
    (z : ℂ) (hz : 0 < z.im) (F : AngularProfilePair) (hF : ∀ a : AngularSegment, 0 ≤ (F.1 a).re) :
    ‖angularProfileAbsoluteMomentTransform β q z F‖ ≤ angularAbsoluteMomentCap q*z.im^(-q) := by
  refine norm_angularAbsoluteMomentTransform_le_height hq hz (measurable_profile_extension_ray β F) ?_
  intro θ hθ
  exact lower_re_angularProfileHomogeneousExtension_of_arc hβ le_rfl F hF (angularRayAsUnitArc hθ)

theorem integrable_angularProfileScalarMomentTransform {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {β q : ℝ} (hq : 0 < q) (z : ℂ) (hz : 0 < z.im)
    {F : Ω → AngularProfilePair} (hF : StronglyMeasurable F)
    (hP : ∀ x (a : AngularSegment), 0 ≤ ((F x).1 a).re) :
    Integrable (fun x => angularProfileScalarMomentTransform β q z (F x)) μ :=
  (integrable_const (z.im^(-q))).mono'
    (stronglyMeasurable_angularProfileScalarMomentTransform β q z hF).aestronglyMeasurable
    (ae_of_all _ fun x => norm_scalarMomentTransform_le_height hq hz (hP x _))

theorem integrable_angularProfileAbsoluteMomentTransform {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {β q : ℝ} (hβ : 0 ≤ β) (hq : 0 < q) (z : ℂ) (hz : 0 < z.im)
    {F : Ω → AngularProfilePair} (hF : StronglyMeasurable F)
    (hP : ∀ x (a : AngularSegment), 0 ≤ ((F x).1 a).re) :
    Integrable (fun x => angularProfileAbsoluteMomentTransform β q z (F x)) μ :=
  (integrable_const (angularAbsoluteMomentCap q*z.im^(-q))).mono'
    (stronglyMeasurable_angularProfileAbsoluteMomentTransform β q z hF).aestronglyMeasurable
    (ae_of_all _ fun x => norm_angularProfileAbsoluteMomentTransform_le_height hβ hq z hz _ (hP x))

end LevyProbe
