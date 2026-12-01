module

public import Gaussian.GOEShiftArcsineStieltjes
import Mathlib.Analysis.SpecificLimits.Normed

/-! Normalization of the arcsine Stieltjes transform at vertical infinity. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

theorem norm_goeArcsineStieltjes_le_inv_height (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    ‖goeArcsineStieltjes E η‖ ≤ |η|⁻¹ := by
  unfold goeArcsineStieltjes
  refine (norm_integral_le_of_norm_le (integrable_goeArcsineDensity.mul_const |η|⁻¹)
    (ae_of_all _ fun x => ?_)).trans_eq ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (goeArcsineDensity_nonneg x)]
    exact mul_le_mul_of_nonneg_left (norm_helfferScalarResolvent_le_inv_height x E hη)
      (goeArcsineDensity_nonneg x)
  · rw [integral_mul_const, integral_goeArcsineDensity_eq_one, one_mul]

/-- The affine Stieltjes normalization has an explicit height error. -/
theorem norm_mul_goeArcsineStieltjes_add_one_le (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    ‖((E : ℂ) + (η : ℂ) * Complex.I) * goeArcsineStieltjes E η + 1‖ ≤ 2 * |η|⁻¹ := by
  let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
  let A (x : ℝ) := Complex.ofReal (goeArcsineDensity x)
  let R (x : ℝ) := helfferScalarResolvent x E η
  have hAI : Integrable A := Complex.ofRealCLM.integrable_comp integrable_goeArcsineDensity
  have hARI : Integrable (fun x => A x * R x) :=
    integrable_goeArcsineDensity_mul_scalarResolvent E hη
  have hAval : (∫ x, A x) = 1 := by
    simp only [A, integral_complex_ofReal, integral_goeArcsineDensity_eq_one, Complex.ofReal_one]
  have hPoint (x : ℝ) : z * (A x * R x) + A x = (x : ℂ) * A x * R x := by
    have hR : R x = ((x : ℂ)-z)⁻¹ := by simp only [R, helfferScalarResolvent, z, sub_add_eq_sub_sub]
    have hDen : (x : ℂ)-z ≠ 0 := by
      intro he
      have him := congrArg Complex.im he
      simp [z, Complex.mul_im, hη] at him
    rw [hR]
    field_simp [hDen]
    ring
  change ‖z * (∫ x, A x * R x) + 1‖ ≤ _
  rw [← hAval, ← integral_const_mul, ← integral_add (hARI.const_mul z) hAI]
  simp_rw [hPoint]
  calc
    _ ≤ ∫ x, (2 * |η|⁻¹) * goeArcsineDensity x := by
      apply norm_integral_le_of_norm_le (integrable_goeArcsineDensity.const_mul _)
      filter_upwards with x
      by_cases hx : x ∈ Ioo (-2) 2
      · simp only [norm_mul, A, Complex.norm_real, Real.norm_eq_abs x,
          Real.norm_of_nonneg (goeArcsineDensity_nonneg x)]
        calc
          _ ≤ (2 * goeArcsineDensity x) * |η|⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_right (abs_lt.mpr hx).le (goeArcsineDensity_nonneg x))
              (norm_helfferScalarResolvent_le_inv_height x E hη) (norm_nonneg _)
              (mul_nonneg (by norm_num) (goeArcsineDensity_nonneg x))
          _ = _ := by ring
      · simp [A, goeArcsineDensity, goeShiftVarianceEndpoint_zero_outside hx]
    _ = _ := by rw [integral_const_mul, integral_goeArcsineDensity_eq_one, mul_one]

theorem tendsto_goeArcsineStieltjes_atTop (E : ℝ) :
    Tendsto (goeArcsineStieltjes E) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun t : ℝ => t⁻¹) ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simpa only [abs_of_pos ht] using norm_goeArcsineStieltjes_le_inv_height E ht.ne'

theorem tendsto_mul_goeArcsineStieltjes_atTop (E : ℝ) :
    Tendsto (fun t : ℝ => ((E : ℂ) + (t : ℂ) * Complex.I) * goeArcsineStieltjes E t)
      atTop (𝓝 (-1)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hSmall : Tendsto (fun t : ℝ => 2 * t⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hSmall
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simpa only [sub_neg_eq_add, abs_of_pos ht] using norm_mul_goeArcsineStieltjes_add_one_le E ht.ne'

end LevyProbe
