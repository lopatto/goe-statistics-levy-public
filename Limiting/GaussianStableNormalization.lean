module

public import CanonicalDefinitions
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.MeasureTheory.Integral.Gamma

/-! The Gaussian absolute moment and the precise stable-row normalization. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Real

namespace LevyProbe

private theorem integral_abs_rpow_standardGaussian_gamma {α : ℝ} (hα : 0 < α) :
    (∫ x : ℝ, |x| ^ α ∂gaussianReal 0 1) =
      (2 : ℝ) ^ (α / 2) * Real.Gamma ((α + 1) / 2) / Real.sqrt Real.pi := by
  let s := Real.sqrt 2
  have hs : 0 < s := Real.sqrt_pos_of_pos (by norm_num)
  have hsSq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let H (x : ℝ) := |x| ^ α * Real.exp (-|x| ^ (2 : ℝ))
  have hH : (∫ x, H x) = Real.Gamma ((α + 1) / 2) := by
    simpa [H] using TauCeti.integral_abs_rpow_mul_exp_neg_abs_rpow (p := 2) (q := α)
      (by norm_num) (by linarith)
  have hVol : (∫ x : ℝ, |x| ^ α * Real.exp (-(x ^ 2) / 2)) =
      s ^ α * (s * Real.Gamma ((α + 1) / 2)) := by
    calc
      _ = ∫ x : ℝ, s ^ α * H (x / s) := by
        apply integral_congr_ae (ae_of_all _ fun x => ?_)
        unfold H
        rw [abs_div, abs_of_pos hs, Real.rpow_two, div_pow, sq_abs, hsSq, Real.div_rpow (abs_nonneg x) hs.le]
        have hpow : s ^ α ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
        have hExp : -(x ^ 2 / 2) = -(x ^ 2) / 2 := by ring
        rw [hExp, ← mul_assoc]
        field_simp [hpow]
      _ = _ := by
        rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos hs, smul_eq_mul, hH]
  have hsPow : s ^ α = (2 : ℝ) ^ (α / 2) := by
    unfold s
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
    congr 1
    ring
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have hIntegrand (x : ℝ) : gaussianPDFReal 0 1 x • |x| ^ α =
      (Real.sqrt (2 * Real.pi))⁻¹ * (|x| ^ α * Real.exp (-(x ^ 2) / 2)) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    ring
  simp_rw [hIntegrand, integral_const_mul, hVol, hsPow, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
  change (s * Real.sqrt Real.pi)⁻¹ * ((2 : ℝ) ^ (α / 2) * (s * Real.Gamma ((α + 1) / 2))) = _
  field_simp [hs.ne', (Real.sqrt_pos_of_pos Real.pi_pos).ne']

/-- `yjalphaidentity`: the exact positive Gaussian absolute moment in the manuscript. -/
theorem integral_abs_rpow_standardGaussian_eq {α : ℝ} (hα : 0 < α) :
    (∫ x : ℝ, |x| ^ α ∂gaussianReal 0 1) =
      Real.Gamma α / ((2 : ℝ) ^ (α / 2 - 1) * Real.Gamma (α / 2)) := by
  let p := α / 2
  have hp : 0 < p := by dsimp [p]; linarith
  have hΓ := Real.Gamma_pos_of_pos hp
  have h₂ : 0 < (2 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos_of_pos Real.pi_pos
  have hDup := Real.Gamma_mul_Gamma_add_half p
  have hαp : 2 * p = α := by dsimp [p]; ring
  have hpH : p + 1 / 2 = (α + 1) / 2 := by dsimp [p]; ring
  rw [hαp, hpH] at hDup
  rw [integral_abs_rpow_standardGaussian_gamma hα]
  change (2 : ℝ) ^ p * Real.Gamma ((α + 1) / 2) / Real.sqrt Real.pi =
    Real.Gamma α / ((2 : ℝ) ^ (p - 1) * Real.Gamma p)
  apply (div_eq_div_iff hπ.ne' (mul_pos h₂ hΓ).ne').mpr
  calc
    _ = (2 : ℝ) ^ p * (2 : ℝ) ^ (p - 1) *
        (Real.Gamma p * Real.Gamma ((α + 1) / 2)) := by ring
    _ = (2 : ℝ) ^ (p + (p - 1) + (1 - α)) * Real.Gamma α * Real.sqrt Real.pi := by
      rw [hDup, Real.rpow_add (by norm_num : 0 < (2 : ℝ)) (p + (p - 1)) (1 - α),
        Real.rpow_add (by norm_num : 0 < (2 : ℝ)) p (p - 1)]
      ring
    _ = _ := by
      rw [show p + (p - 1) + (1 - α) = 0 by dsimp [p]; ring, Real.rpow_zero, one_mul]

/-- `sigmaexpectationidentity`: the product of the squared-entry coefficient and the Gaussian
absolute moment equals the positive stable Laplace coefficient. -/
theorem stableScale_gaussian_abs_rpow_normalization {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) :
    (2 : ℝ) ^ (α / 2) * (stableScale α) ^ α * (∫ x : ℝ, |x| ^ α ∂gaussianReal 0 1) =
      Real.Gamma (1 - α / 2) := by
  let p := α / 2
  have hp : 0 < p := by dsimp [p]; linarith
  have hp₁ : p < 1 := by dsimp [p]; linarith
  have hsin : 0 < Real.sin (Real.pi * p) := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hp)
    (by nlinarith [Real.pi_pos])
  have hΓα := Real.Gamma_pos_of_pos hα
  have hΓp := Real.Gamma_pos_of_pos hp
  have hBase : 0 < Real.pi / (2 * Real.sin (Real.pi * p) * Real.Gamma α) := by positivity
  have hStable : (stableScale α) ^ α = Real.pi / (2 * Real.sin (Real.pi * p) * Real.Gamma α) := by
    unfold stableScale
    rw [show Real.pi * α / 2 = Real.pi * p by dsimp [p]; ring]
    change ((Real.pi / (2 * Real.sin (Real.pi * p) * Real.Gamma α)) ^ (1 / α : ℝ)) ^ α = _
    rw [← Real.rpow_mul hBase.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  rw [hStable, integral_abs_rpow_standardGaussian_eq hα]
  change (2 : ℝ) ^ p * (Real.pi / (2 * Real.sin (Real.pi * p) * Real.Gamma α)) *
    (Real.Gamma α / ((2 : ℝ) ^ (p - 1) * Real.Gamma p)) = Real.Gamma (1 - p)
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  have hTwo : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) _
  have hRef := Real.Gamma_mul_Gamma_one_sub p
  calc
    _ = Real.pi / Real.sin (Real.pi * p) / Real.Gamma p := by
      field_simp [hsin.ne', hΓα.ne', hΓp.ne', hTwo.ne']
    _ = _ := by rw [← hRef, mul_div_cancel_left₀ _ hΓp.ne']

end LevyProbe
