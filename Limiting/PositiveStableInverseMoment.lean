module

public import Limiting.StableInverseBounds
import Limiting.Sector
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod

/-! All inverse moments of the normalized positive stable law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

/-- The positive stable inverse-power moment is finite and has its exact Gamma value. -/
theorem integrable_and_integral_rpow_neg_positiveStableMeasure {p q : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hq : 0 < q) :
    Integrable (fun x : ℝ => x ^ (-q)) (positiveStableMeasure p) ∧
      (∫ x : ℝ, x ^ (-q) ∂positiveStableMeasure p) =
        Real.Gamma (1 - p) ^ (-q / p) * Real.Gamma (q / p) / (p * Real.Gamma q) := by
  let μ := positiveStableMeasure p
  let ν := volume.restrict (Ioi (0 : ℝ))
  let c := Real.Gamma (1 - p)
  let F (v : ℝ × ℝ) := v.2 ^ (q - 1) * Real.exp (-(v.2 * v.1))
  let B (t : ℝ) := t ^ (q - 1) * Real.exp (-(c * t ^ p))
  let : IsProbabilityMeasure μ := isProbabilityMeasure_positiveStableMeasure hp hp₁
  have hc : 0 < c := Real.Gamma_pos_of_pos (by linarith)
  have hB : Integrable B ν := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := p) (s := q - 1) (by linarith) hp hc
    simpa only [B, ν, IntegrableOn, neg_mul] using h
  have hM : Measurable F := by unfold F; fun_prop
  have hNorm (x t : ℝ) (ht : 0 < t) : ‖F (x, t)‖ = F (x, t) :=
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
  have hA (t : ℝ) (ht : 0 < t) : (∫ x, F (x, t) ∂μ) = B t := by
    change (∫ x, t ^ (q - 1) * Real.exp (-(t * x)) ∂positiveStableMeasure p) =
      t ^ (q - 1) * Real.exp (-(Real.Gamma (1 - p) * t ^ p))
    rw [integral_const_mul, integral_exp_neg_mul_positiveStableMeasure hp hp₁ ht.le]
  have hFI : Integrable F (μ.prod ν) := by
    refine (integrable_prod_iff' hM.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
      have hMeas : Measurable (fun x => F (x, t)) := hM.comp (measurable_id.prodMk measurable_const)
      refine (integrable_const (t ^ (q - 1))).mono' hMeas.aestronglyMeasurable ?_
      filter_upwards [ae_nonneg_positiveStableMeasure hp hp₁] with x hx
      rw [hNorm x t ht]
      change t ^ (q - 1) * Real.exp (-(t * x)) ≤ t ^ (q - 1)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le hx))) (Real.rpow_nonneg ht.le _)
    · refine hB.congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
      simp_rw [hNorm _ t ht]
      exact (hA t ht).symm
  have hPoint (x : ℝ) (hx : 0 < x) : (∫ t, F (x, t) ∂ν) = Real.Gamma q * x ^ (-q) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := q - 1) (b := x)
      zero_lt_one (by linarith) hx
    simpa only [F, ν, Real.rpow_one, div_one, mul_one, sub_add_cancel, neg_mul, mul_comm x, mul_comm (Real.Gamma q)] using h
  have hLeft : Integrable (fun x : ℝ => Real.Gamma q * x ^ (-q)) μ :=
    hFI.integral_prod_left.congr ((ae_pos_positiveStableMeasure hp hp₁).mono fun x hx => hPoint x hx)
  have hΓ := (Real.Gamma_pos_of_pos hq).ne'
  constructor
  · simpa only [← mul_assoc, inv_mul_cancel₀ hΓ, one_mul] using hLeft.const_mul (Real.Gamma q)⁻¹
  · have hRight : (∫ t, B t ∂ν) = c ^ (-q / p) * (1 / p) * Real.Gamma (q / p) := by
      have h := integral_rpow_mul_exp_neg_mul_rpow (p := p) (q := q - 1) (b := c) hp (by linarith) hc
      simpa only [ν, B, neg_mul, sub_add_cancel] using h
    have hEq : Real.Gamma q * (∫ x : ℝ, x ^ (-q) ∂μ) = c ^ (-q / p) * (1 / p) * Real.Gamma (q / p) := by
      rw [← integral_const_mul, ← hRight]
      calc
        _ = ∫ x, ∫ t, F (x, t) ∂ν ∂μ :=
          integral_congr_ae ((ae_pos_positiveStableMeasure hp hp₁).mono fun x hx => (hPoint x hx).symm)
        _ = ∫ t, ∫ x, F (x, t) ∂μ ∂ν := integral_integral_swap hFI
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
          exact hA t ht
    change (∫ x : ℝ, x ^ (-q) ∂μ) = c ^ (-q / p) * Real.Gamma (q / p) / (p * Real.Gamma q)
    calc
      _ = (Real.Gamma q * ∫ x : ℝ, x ^ (-q) ∂μ) / Real.Gamma q := by field_simp
      _ = _ := by rw [hEq]; ring

end LevyProbe
