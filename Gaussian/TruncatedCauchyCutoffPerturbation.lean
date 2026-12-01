module

public import Gaussian.CauchyGeneratorEnvelope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Moving the continuum cutoff to a neighboring label boundary. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory

namespace LevyProbe

/-- The same paired generator at two nonnegative cutoffs differs by at
most the thickness of the removed strip times the Hessian bound. This
accounts for an integer label radius and a real continuum cutoff. -/
theorem abs_truncatedCauchySymmetricGenerator_sub_le_of_cutoffs
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {density a b M : ℝ} (hDensity : 0 ≤ density)
    (ha : 0 ≤ a) (hab : a ≤ b) (x : ℝ)
    (hSecond : ∀ y ∈ Icc (x - b) (x + b), |iteratedDeriv 2 f y| ≤ M) :
    |truncatedCauchySymmetricGenerator density a f x - truncatedCauchySymmetricGenerator density b f x| ≤
      2 * density * M * (b - a) := by
  let g (z : ℝ) := (f (x + z) + f (x - z) - 2 * f x) / z^2
  have hNorm (z : ℝ) (hz : z ∈ Ioc 0 b) : ‖g z‖ ≤ 2 * M := by
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg z)]
    exact (div_le_iff₀ (sq_pos_of_pos hz.1)).mpr <|
      abs_symmetric_second_difference_le hf hz.1 fun y hy =>
        hSecond y ⟨(sub_le_sub_left hz.2 x).trans hy.1,hy.2.trans (add_le_add_right hz.2 x)⟩
  have hMeas : Measurable g := by
    have hfMeas := hf.continuous.measurable
    dsimp only [g]
    fun_prop
  have hInt : IntervalIntegrable g volume 0 b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.trans hab)).mpr
    exact (integrable_const (μ := volume.restrict (Ioc 0 b)) (2 * M)).mono'
      hMeas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono hNorm)
  have hIntLeft : IntervalIntegrable g volume 0 a := hInt.mono (by
    rw [uIcc_of_le ha,uIcc_of_le (ha.trans hab)]
    exact Icc_subset_Icc_right hab) le_rfl
  have hIntRight : IntervalIntegrable g volume a b := hInt.mono (by
    rw [uIcc_of_le hab,uIcc_of_le (ha.trans hab)]
    exact Icc_subset_Icc_left ha) le_rfl
  have hNormRight : |∫ z in a..b, g z| ≤ 2 * M * (b - a) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := a) (b := b)
      (C := 2 * M) fun z hz => by
        have hza : z ∈ Ioc a b := by simpa only [uIoc_of_le hab] using hz
        exact hNorm z ⟨ha.trans_lt hza.1,hza.2⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h
  change |density * (∫ z in Ioc 0 a, g z) - density * (∫ z in Ioc 0 b, g z)| ≤ _
  rw [← intervalIntegral.integral_of_le ha, ← intervalIntegral.integral_of_le (ha.trans hab),
    ← intervalIntegral.integral_add_adjacent_intervals hIntLeft hIntRight]
  rw [show density * (∫ z in 0..a, g z) - density * ((∫ z in 0..a, g z) + ∫ z in a..b, g z) =
    -(density * ∫ z in a..b, g z) by ring, abs_neg, abs_mul, abs_of_nonneg hDensity]
  exact (mul_le_mul_of_nonneg_left hNormRight hDensity).trans_eq (by ring)

end LevyProbe
