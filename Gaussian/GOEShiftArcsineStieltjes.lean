module

public import Gaussian.GOEShiftArcsine
public import Gaussian.ShiftHelfferIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The algebraic relation between the arcsine and semicircle Stieltjes transforms. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- The arcsine transform with the manuscript's \((x-z)^{-1}\) convention. -/
def goeArcsineStieltjes (E η : ℝ) : ℂ :=
  ∫ x, Complex.ofReal (goeArcsineDensity x) * helfferScalarResolvent x E η

/-- The semicircle transform with the manuscript's \((x-z)^{-1}\) convention. -/
def goeSemicircleStieltjes (E η : ℝ) : ℂ :=
  ∫ x, Complex.ofReal (semicircleDensity x) * helfferScalarResolvent x E η

theorem integrable_goeArcsineDensity_mul_scalarResolvent (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Integrable (fun x => Complex.ofReal (goeArcsineDensity x) * helfferScalarResolvent x E η) := by
  have hR : Measurable (fun x : ℝ => helfferScalarResolvent x E η) := by
    unfold helfferScalarResolvent
    fun_prop
  have hA : Measurable (fun x => Complex.ofReal (goeArcsineDensity x)) :=
    Complex.continuous_ofReal.measurable.comp measurable_goeArcsineDensity
  refine (integrable_goeArcsineDensity.mul_const |η|⁻¹).mono'
    (hA.mul hR).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (goeArcsineDensity_nonneg x)]
  exact mul_le_mul_of_nonneg_left (norm_helfferScalarResolvent_le_inv_height x E hη)
    (goeArcsineDensity_nonneg x)

/-- The arcsine transform times \(4-z^2\) is \(z+2m_{\rm sc}\). -/
theorem goeArcsineStieltjes_mul_four_sub_sq (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
    2 * goeSemicircleStieltjes E η + z = (4-z^2) * goeArcsineStieltjes E η := by
  intro z
  let R (x : ℝ) := helfferScalarResolvent x E η
  let A (x : ℝ) := Complex.ofReal (goeArcsineDensity x)
  let X (x : ℝ) := Complex.ofReal (x * goeArcsineDensity x)
  have hAI : Integrable A := Complex.ofRealCLM.integrable_comp integrable_goeArcsineDensity
  have hXI : Integrable X := Complex.ofRealCLM.integrable_comp integrable_mul_goeArcsineDensity
  have hARI : Integrable (fun x => A x * R x) :=
    integrable_goeArcsineDensity_mul_scalarResolvent E hη
  have hPoint (x : ℝ) : 2 * (Complex.ofReal (semicircleDensity x) * R x) =
      (4-z^2) * (A x * R x) - X x - z * A x := by
    have hDen : (x : ℂ) - z ≠ 0 := by
      intro he
      have him := congrArg Complex.im he
      simp [z, Complex.mul_im, hη] at him
    have hPole : R x = ((x : ℂ) - z)⁻¹ := by
      simp only [R, helfferScalarResolvent, z, sub_add_eq_sub_sub]
    rw [semicircleDensity_eq_goeArcsineDensity, hPole]
    change 2 * (Complex.ofReal (((4-x^2)/2) * goeArcsineDensity x) * ((x : ℂ)-z)⁻¹) =
      (4-z^2) * (A x * ((x : ℂ)-z)⁻¹) - X x - z * A x
    dsimp only [A, X]
    push_cast
    field_simp [hDen]
    ring
  have hInt : Integrable (fun x => (4-z^2) * (A x * R x) - X x) :=
    (hARI.const_mul _).sub hXI
  change 2 * (∫ x, Complex.ofReal (semicircleDensity x) * R x) + z =
    (4-z^2) * ∫ x, A x * R x
  rw [← integral_const_mul]
  simp_rw [hPoint]
  rw [integral_sub hInt (hAI.const_mul z), integral_sub (hARI.const_mul _) hXI,
    integral_const_mul, integral_const_mul]
  have hAval : (∫ x, A x) = 1 := by
    simp only [A, integral_complex_ofReal, integral_goeArcsineDensity_eq_one, Complex.ofReal_one]
  have hXval : (∫ x, X x) = 0 := by
    simp only [X, integral_complex_ofReal, integral_mul_goeArcsineDensity_eq_zero, Complex.ofReal_zero]
  rw [hAval, hXval]
  ring

/-- The inverse loop stability coefficient is exactly minus the arcsine
Stieltjes transform once the semicircle quadratic equation is imposed. -/
theorem goeArcsineStieltjes_eq_neg_inv_semicircleSlope (E : ℝ) {η : ℝ} (hη : η ≠ 0)
    (hRoot : 1 + ((E : ℂ) + (η : ℂ) * Complex.I) * goeSemicircleStieltjes E η +
      (goeSemicircleStieltjes E η)^2 = 0) :
    goeArcsineStieltjes E η =
      -(((E : ℂ) + (η : ℂ) * Complex.I) + 2 * goeSemicircleStieltjes E η)⁻¹ := by
  let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
  let m := goeSemicircleStieltjes E η
  let b := z + 2*m
  change 1 + z*m + m^2 = 0 at hRoot
  have hB : b^2 = z^2-4 := by
    dsimp only [b]
    linear_combination 4 * hRoot
  have hb (c : ℝ) : z - (c : ℂ) ≠ 0 := by
    intro he
    have him := congrArg Complex.im he
    simp [z, Complex.mul_im, hη] at him
  have hb₀ : b ≠ 0 := by
    intro h
    have hprod : (z-2)*(z+2) ≠ 0 := mul_ne_zero
      (by simpa only [Complex.ofReal_ofNat] using hb 2)
      (by simpa only [Complex.ofReal_neg, Complex.ofReal_ofNat, sub_neg_eq_add] using hb (-2))
    apply hprod
    rw [show (z-2)*(z+2) = z^2-4 by ring, ← hB, h, zero_pow (by norm_num : 2 ≠ 0)]
  have hEq : -(b^2) * goeArcsineStieltjes E η = b := by
    rw [hB, neg_sub]
    simpa only [b, add_comm z] using (goeArcsineStieltjes_mul_four_sub_sq E hη).symm
  change goeArcsineStieltjes E η = -b⁻¹
  apply mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 hb₀))
  rw [hEq]
  field_simp [hb₀]

end LevyProbe
