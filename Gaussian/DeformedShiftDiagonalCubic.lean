module

public import Gaussian.DeformedShiftDiagonalMoments

/-! The signed diagonal cubic vanishes by the exact symmetry of the
real Gaussian diagonal coordinate. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace LevyProbe

theorem integral_cube_gaussianDiagonalVariance_coordinate (t : ℝ) (n : ℕ) :
    (∫ x : ℝ, (x : ℂ)^3 ∂gaussianReal 0 (Real.toNNReal (2*t/(n : ℝ)))) = 0 := by
  let μ := gaussianReal 0 (Real.toNNReal (2*t/(n : ℝ)))
  let F (x : ℝ) := (x : ℂ)^3
  have hF : Measurable F := Complex.continuous_ofReal.measurable.pow_const 3
  have hMap : μ.map (fun x : ℝ => -x) = μ := by
    simp only [μ,gaussianReal_map_neg,neg_zero]
  have hI : (∫ x, F x ∂μ) = ∫ x, F (-x) ∂μ := by
    have h := integral_map (μ := μ) measurable_neg.aemeasurable
      (hF.aestronglyMeasurable : AEStronglyMeasurable F (μ.map (fun x : ℝ => -x)))
    rwa [hMap] at h
  have hNeg (x : ℝ) : F (-x) = -F x := by
    simp only [F,Complex.ofReal_neg]
    ring
  simp_rw [hNeg,integral_neg] at hI
  change (∫ x, F x ∂μ) = 0
  linear_combination hI/2

end LevyProbe
