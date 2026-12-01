module

public import Gaussian.GOEShiftVarianceByParts
public import Gaussian.GOEShiftVarianceEnergy

/-! The divided-difference form of the BEYY GOE variance. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

private theorem semicircle_divided_weight_eq (x y : ℝ) :
    goeArcsineDensity x *
        (semicircleDensity y + (y/2) * goeArcsineDensity y * (y-x)) =
      (1 / (2 * Real.pi^2)) * goeShiftVarianceWeight x y := by
  rw [semicircleDensity_eq_goeArcsineDensity]
  calc
    _ = ((4-x*y)/2) * goeArcsineDensity x * goeArcsineDensity y := by ring
    _ = _ := by
      simp only [goeArcsineDensity, goeShiftVarianceEndpoint, goeShiftVarianceWeight,
        div_eq_mul_inv, mul_inv_rev, pow_two, one_mul]
      ring

/-- The unnormalized arcsine-semicircle divided-difference expression is
exactly the GOE variance divided by two. -/
theorem twice_integral_arcsine_semicircle_dividedDifference_eq_goeShiftDifferenceEnergy
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {C : ℝ}
    (hC : ∀ x, |deriv f x| ≤ C) :
    2 * (∫ x, goeArcsineDensity x *
      ∫ y, semicircleDensity y * deriv f y * spectralDividedDifference f x y) =
      (1 / (2 * Real.pi^2)) * goeShiftDifferenceEnergy f := by
  let S := Ioo (-2 : ℝ) 2
  let J (x : ℝ) := ∫ y, semicircleDensity y * deriv f y * spectralDividedDifference f x y
  let A (x : ℝ) := goeArcsineDensity x
  let T (x y : ℝ) := (semicircleDensity y + (y / 2) * A y * (y-x)) *
    spectralDividedDifference f x y ^ 2
  have hA₀ (x : ℝ) (hx : x ∉ S) : A x = 0 := by
    simp only [A, goeArcsineDensity, goeShiftVarianceEndpoint_zero_outside hx, mul_zero]
  have hS (x : ℝ) : 2 * (A x * J x) = (1 / (2 * Real.pi^2)) *
      ∫ y in S, goeShiftVarianceWeight x y * mesoscopicDifferenceQuotientSq f x y := by
    have hIBP : 2 * J x = ∫ y, T x y :=
      twice_integral_semicircle_mul_deriv_dividedDifference hf hC x
    calc
      _ = A x * (2 * J x) := by ring
      _ = A x * ∫ y, T x y := by rw [hIBP]
      _ = ∫ y in S, A x * T x y := by
        rw [← integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro y hy
        simp only [T, semicircleDensity_eq_goeArcsineDensity y, show goeArcsineDensity y = A y from rfl,
          hA₀ y hy, mul_zero, zero_mul, add_zero]
      _ = _ := by
        rw [← integral_const_mul]
        have hAE : ∀ᵐ y : ℝ ∂volume.restrict S, y ≠ x := by
          apply ae_restrict_of_ae
          rw [ae_iff]
          simp
        apply integral_congr_ae
        filter_upwards [hAE] with y hy
        dsimp only [T, A]
        rw [← mul_assoc, semicircle_divided_weight_eq,
          spectralDividedDifference_sq_eq_mesoscopicDifferenceQuotientSq hy, mul_assoc]
  change 2 * (∫ x, A x * J x) = _
  have hOuter : 2 * (∫ x, A x * J x) = ∫ x in S, 2 * (A x * J x) := by
    rw [← integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    simp only [hA₀ x hx, zero_mul, mul_zero]
  rw [hOuter]
  simp only [hS, integral_const_mul]
  rfl

end LevyProbe
