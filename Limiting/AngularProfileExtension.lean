module

public import Limiting.AngularArcCoordinates
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Reconstruction of homogeneous angular values from the normalized segment. -/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- A total map to the normalized angular segment. In the first quadrant,
clamping has no effect. -/
def normalizeAngularProfileDirection (u : ℂ) : AngularSegment :=
  clampAngularSegment (u.re/(u.re+u.im))

/-- Homogeneous extension to the closed first quadrant. The zero extension
outside the quadrant lets integral kernels be expressed as total functions. -/
def angularProfileHomogeneousExtension (β : ℝ) (F : AngularProfilePair) (u : ℂ) : ℂ :=
  if 0 ≤ u.re ∧ 0 ≤ u.im ∧ 0 < u.re+u.im then
    (((u.re+u.im)^β : ℝ) : ℂ) * F.1 (normalizeAngularProfileDirection u)
  else 0

theorem stronglyMeasurable_angularProfileHomogeneousExtension {Ω : Type*} [MeasurableSpace Ω]
    (β : ℝ) {F : Ω → AngularProfilePair} {u : Ω → ℂ}
    (hF : StronglyMeasurable F) (hu : Measurable u) :
    StronglyMeasurable (fun w => angularProfileHomogeneousExtension β (F w) (u w)) := by
  have hRe : Measurable (fun w => (u w).re) := Complex.continuous_re.measurable.comp hu
  have hIm : Measurable (fun w => (u w).im) := Complex.continuous_im.measurable.comp hu
  have hS := hRe.add hIm
  have hD := continuous_clampAngularSegment.measurable.comp (hRe.div hS)
  have hEval : Continuous (fun fa : C(AngularSegment, ℂ) × AngularSegment => fa.1 fa.2) := continuous_eval
  have hV := hEval.comp_stronglyMeasurable (hF.fst.prodMk hD.stronglyMeasurable)
  have hScale := Complex.continuous_ofReal.measurable.comp ((measurable_rpow_const β).comp hS)
  exact StronglyMeasurable.ite ((measurableSet_le measurable_const hRe).inter
    ((measurableSet_le measurable_const hIm).inter (measurableSet_lt measurable_const hS)))
    (hScale.stronglyMeasurable.mul hV) stronglyMeasurable_const

/-- The homogeneous reconstruction scales the normalized direction by `Re u + Im u`. -/
theorem eq_scale_normalizeAngularProfileDirection {u : ℂ} (hre : 0 ≤ u.re)
    (him : 0 ≤ u.im) (hu : 0 < u.re+u.im) :
    u = ((u.re+u.im : ℝ) : ℂ)*normalizedAngularDirection (normalizeAngularProfileDirection u) := by
  let S := u.re+u.im
  have hRe : u.re ≤ S := le_add_of_nonneg_right him
  have hA : u.re / S ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hre hu.le,(div_le_one hu).2 hRe⟩
  have hNorm : ((normalizeAngularProfileDirection u : AngularSegment) : ℝ) = u.re/S := by
    change max 0 (min 1 (u.re/S)) = _
    rw [min_eq_right hA.2,max_eq_right hA.1]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    change u.re = S*((normalizeAngularProfileDirection u : AngularSegment) : ℝ)
    rw [hNorm]
    field_simp [show S ≠ 0 from hu.ne']
  · rw [Complex.im_ofReal_mul]
    change u.im = S*(1-((normalizeAngularProfileDirection u : AngularSegment) : ℝ))
    rw [hNorm]
    field_simp [show S ≠ 0 from hu.ne']
    dsimp only [S]
    ring

theorem normalizeAngularProfileDirection_coe_arc (u : AngularUnitArc) :
    normalizeAngularProfileDirection u = angularArcToSegment u := by
  change clampAngularSegment ((angularArcToSegment u : AngularSegment) : ℝ) = angularArcToSegment u
  exact clampAngularSegment_coe _

/-- On the manuscript's unit arc the extension coincides with the value component
of the exact change of coordinates. -/
theorem angularProfileHomogeneousExtension_of_arc (β r : ℝ) (F : AngularProfilePair) (u : AngularUnitArc) :
    angularProfileHomogeneousExtension β F u = (angularArcProfileComponents β r F u).1 := by
  unfold angularProfileHomogeneousExtension
  rw [ite_eq_left ⟨u.property.1,u.property.2.1,zero_lt_one.trans_le (angularArcScale_bounds u).1⟩,
    normalizeAngularProfileDirection_coe_arc]
  rfl

/-- A positive lower bound on the normalized segment remains valid on the arc. -/
theorem lower_re_angularProfileHomogeneousExtension_of_arc {β d : ℝ} (hβ : 0 ≤ β) (hd : 0 ≤ d)
    (F : AngularProfilePair) (hF : ∀ a : AngularSegment, d ≤ (F.1 a).re) (u : AngularUnitArc) :
    d ≤ (angularProfileHomogeneousExtension β F u).re := by
  rw [angularProfileHomogeneousExtension_of_arc β 0 F u]
  change d ≤ ((((angularArcScale (u : ℂ))^β : ℝ) : ℂ) * F.1 (angularArcToSegment u)).re
  rw [Complex.re_ofReal_mul]
  have h := hF (angularArcToSegment u)
  exact h.trans (le_mul_of_one_le_left (hd.trans h) (Real.one_le_rpow (angularArcScale_bounds u).1 hβ))

/-- The arc value difference is bounded by twice the weighted segment norm difference. -/
theorem norm_angularProfileHomogeneousExtension_sub_le_of_arc {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (F G : AngularProfilePair) (u : AngularUnitArc) :
    ‖angularProfileHomogeneousExtension β F u-angularProfileHomogeneousExtension β G u‖ ≤ 2*‖F-G‖ := by
  rw [angularProfileHomogeneousExtension_of_arc β 0 F u,angularProfileHomogeneousExtension_of_arc β 0 G u]
  let a := angularArcToSegment u
  let c := angularArcScale (u : ℂ)
  change ‖((c^β : ℝ) : ℂ)*F.1 a-((c^β : ℝ) : ℂ)*G.1 a‖ ≤ _
  have hC : 0 ≤ c := (zero_le_one.trans (angularArcScale_bounds u).1)
  rw [← mul_sub,norm_mul,Complex.norm_of_nonneg (Real.rpow_nonneg hC _)]
  have hV : ‖F.1 a-G.1 a‖ ≤ ‖F-G‖ :=
    ((F-G).1.norm_coe_le_norm a).trans (le_max_left _ _)
  have hPow : c^β ≤ 2 := by
    calc
      _ ≤ (2:ℝ)^β := Real.rpow_le_rpow hC (angularArcScale_bounds u).2 hβ
      _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ₁
      _ = _ := Real.rpow_one _
  exact mul_le_mul hPow hV (norm_nonneg _) zero_le_two

/-- Evaluation at the real direction is evaluation at the right endpoint. -/
theorem angularProfileHomogeneousExtension_one (β : ℝ) (F : AngularProfilePair) :
    angularProfileHomogeneousExtension β F 1 = F.1 ⟨1,zero_le_one,le_refl _⟩ := by
  unfold angularProfileHomogeneousExtension normalizeAngularProfileDirection
  simp only [Complex.one_re,Complex.one_im,add_zero,zero_le_one,le_refl,zero_lt_one,
    and_self,ite_true,Real.one_rpow,Complex.ofReal_one,one_mul,div_one]
  congr 1
  exact clampAngularSegment_coe (⟨1,zero_le_one,le_refl _⟩ : AngularSegment)

end LevyProbe
