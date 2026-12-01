module

public import Limiting.FirstQuadrantPolar
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The radial and angular factors of a product of two Gamma weights. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Real

namespace LevyProbe

theorem gammaWeight_in_polarCoordinates {r θ q : ℝ} (hr : 0 < r)
    (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) :
    r * ((r * cos θ) ^ (q / 2 - 1) * (r * sin θ) ^ (q / 2 - 1)) =
      (2 : ℝ) ^ (1 - q / 2) * (r ^ (q - 1) * sin (2 * θ) ^ (q / 2 - 1)) := by
  let k := q / 2 - 1
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hsin₂ : 0 < sin (2 * θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hRs : r ^ (1 : ℝ) * r ^ k * r ^ k = r ^ (q - 1) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    unfold k
    ring
  have hSinEq : cos θ * sin θ = sin (2 * θ) / 2 := by rw [sin_two_mul]; ring
  have hTrig : (cos θ * sin θ) ^ k = (2 : ℝ) ^ (1 - q / 2) * sin (2 * θ) ^ k := by
    rw [hSinEq, Real.div_rpow hsin₂.le (by norm_num : 0 ≤ (2 : ℝ)), div_eq_inv_mul]
    rw [show 1 - q / 2 = -k by unfold k; ring, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
  change r * ((r * cos θ) ^ k * (r * sin θ) ^ k) = _
  rw [Real.mul_rpow hr.le hcos.le, Real.mul_rpow hr.le hsin.le]
  calc
    _ = (r ^ (1 : ℝ) * r ^ k * r ^ k) * (cos θ * sin θ) ^ k := by
      rw [Real.rpow_one, Real.mul_rpow hcos.le hsin.le]
      ring
    _ = _ := by rw [hRs, hTrig]; unfold k; ring

/-- Exact conversion of the paired Gamma integral to radial and angular coordinates. -/
theorem integral_pairGammaWeight_eq_polar (q : ℝ) (f : ℝ × ℝ → ℂ) :
    (∫ x in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      ((x.1 ^ (q / 2 - 1) * x.2 ^ (q / 2 - 1) : ℝ) : ℂ) * f x) =
      (((2 : ℝ) ^ (1 - q / 2) : ℝ) : ℂ) *
        ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (π / 2),
          ((p.1 ^ (q - 1) * sin (2 * p.2) ^ (q / 2 - 1) : ℝ) : ℂ) *
            f (p.1 * cos p.2, p.1 * sin p.2) := by
  rw [integral_firstQuadrant_eq_polar, ← integral_const_mul]
  apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  change p.1 • (((((p.1 * cos p.2) ^ (q / 2 - 1) *
      (p.1 * sin p.2) ^ (q / 2 - 1) : ℝ)) : ℂ) * f (p.1 * cos p.2, p.1 * sin p.2)) = _
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    gammaWeight_in_polarCoordinates hp.1 hp.2.1 hp.2.2, Complex.ofReal_mul, mul_assoc]

/-- The radial and angular Gamma variables are jointly integrable whenever the corresponding
Cartesian integrand is integrable. -/
theorem integrableOn_pairGammaWeight_polar (q : ℝ) (f : ℝ × ℝ → ℂ)
    (hf : IntegrableOn (fun x : ℝ × ℝ =>
      ((x.1 ^ (q / 2 - 1) * x.2 ^ (q / 2 - 1) : ℝ) : ℂ) * f x)
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) :
    IntegrableOn (fun p : ℝ × ℝ =>
      ((p.1 ^ (q - 1) * sin (2 * p.2) ^ (q / 2 - 1) : ℝ) : ℂ) *
        f (p.1 * cos p.2, p.1 * sin p.2)) (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (π / 2)) := by
  have h := (integrableOn_firstQuadrant_iff_polar _).mp hf
  let c : ℂ := ((2 : ℝ) ^ (1 - q / 2) : ℝ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
  refine (h.const_mul c⁻¹).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
  have hp₁ : 0 < p.1 := hp.1
  have hp₂ : p.2 ∈ Ioo (0 : ℝ) (π / 2) := hp.2
  change c⁻¹ * (p.1 • (((((p.1 * cos p.2) ^ (q / 2 - 1) *
      (p.1 * sin p.2) ^ (q / 2 - 1) : ℝ)) : ℂ) * f (p.1 * cos p.2, p.1 * sin p.2))) = _
  rw [Complex.real_smul, ← mul_assoc (p.1 : ℂ), ← Complex.ofReal_mul,
    gammaWeight_in_polarCoordinates hp₁ hp₂.1 hp₂.2, Complex.ofReal_mul]
  change c⁻¹ * ((c * ((p.1 ^ (q - 1) * sin (2 * p.2) ^ (q / 2 - 1) : ℝ) : ℂ)) *
    f (p.1 * cos p.2, p.1 * sin p.2)) = _
  rw [mul_assoc c, ← mul_assoc c⁻¹, inv_mul_cancel₀ hc, one_mul]

end LevyProbe
