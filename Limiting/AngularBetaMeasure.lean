module

public import Limiting.AngularMomentWeight
public import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Beta weights and their probability normalization for the angular linearization. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval Real

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

def angularBetaWeight (a b x : ℝ) : ℝ := x ^ (a - 1) * (1 - x) ^ (b - 1)

theorem angularBetaWeight_nonneg {a b x : ℝ} (hx : x ∈ Ioo 0 1) :
    0 ≤ angularBetaWeight a b x :=
  mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)

theorem measurable_angularBetaWeight (a b : ℝ) : Measurable (angularBetaWeight a b) := by
  unfold angularBetaWeight
  fun_prop

theorem integrableOn_angularBetaWeight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (angularBetaWeight a b) (Ioo 0 1) := by
  have h := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ)) (by simpa) (by simpa)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
  refine (IntegrableOn.mono_set h.norm Ioo_subset_Ioc_self).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx₀ : 0 ≤ x := hx.1.le
  have hx₁ : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  rw [show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; rfl,
    show (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) by push_cast; rfl,
    show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hx₀,
    ← Complex.ofReal_cpow hx₁, ← Complex.ofReal_mul]
  exact Complex.norm_of_nonneg (angularBetaWeight_nonneg (a := a) (b := b) hx)

/-- Integration against the beta probability is a normalized weighted set integral. -/
theorem integral_betaMeasure_eq_angularBetaWeight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℂ) :
    (∫ x, f x ∂betaMeasure a b) = (beta a b)⁻¹ •
      ∫ x in Ioo (0 : ℝ) 1, angularBetaWeight a b x • f x := by
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul]
  · rw [← integral_smul, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, smul_smul]
      change (betaPDF a b x).toReal • f x = ((beta a b)⁻¹ * angularBetaWeight a b x) • f x
      unfold betaPDF betaPDFReal angularBetaWeight
      rw [ite_eq_left (show 0 < x ∧ x < 1 from hx), ENNReal.toReal_ofReal
        (mul_nonneg (mul_nonneg (one_div_nonneg.mpr (beta_pos ha hb).le)
          (Real.rpow_nonneg hx.1.le _)) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _))]
      rw [one_div, mul_assoc]
    · rw [Set.indicator_of_notMem hx]
      by_cases hx₀ : x ≤ 0
      · simp [betaPDF_eq_zero_of_nonpos hx₀]
      · have hx₁ : 1 ≤ x := le_of_not_gt fun h => hx ⟨lt_of_not_ge hx₀, h⟩
        simp [betaPDF_eq_zero_of_one_le hx₁]
  · exact (measurable_betaPDFReal a b).ennreal_ofReal
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

theorem integral_angularBetaWeight_eq_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℂ) :
    (∫ x in Ioo (0 : ℝ) 1, angularBetaWeight a b x • f x) =
      beta a b • ∫ x, f x ∂betaMeasure a b := by
  rw [integral_betaMeasure_eq_angularBetaWeight ha hb, smul_smul, mul_inv_cancel₀ (beta_pos ha hb).ne', one_smul]

theorem integral_betaMeasure_one_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℂ) :
    (∫ t, f (1 - t) ∂betaMeasure a b) = ∫ t, f t ∂betaMeasure b a := by
  rw [integral_betaMeasure_eq_angularBetaWeight ha hb, integral_betaMeasure_eq_angularBetaWeight hb ha]
  have hB : beta a b = beta b a := by unfold beta; rw [mul_comm (Real.Gamma a), add_comm a b]
  rw [hB]
  congr 1
  simp_rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hF (t : ℝ) : angularBetaWeight a b t = angularBetaWeight b a (1 - t) := by
    unfold angularBetaWeight
    rw [sub_sub_cancel, mul_comm]
  simp_rw [hF]
  rw [intervalIntegral.integral_comp_sub_left (f := fun t => angularBetaWeight b a t • f t) 1,
    sub_self, sub_zero]

/-- The beta derivative kernel has precisely the square of the positive seed normalization. -/
theorem angularBetaDerivativeNormalization {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    beta β β * beta (1 - β) (2 * β) / Real.Gamma β ^ 2 =
      Real.Gamma (1 - β) / (β * Real.Gamma β) := by
  have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hG₂ : Real.Gamma (2 * β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  unfold beta
  rw [show β + β = 2 * β by ring, show 1 - β + 2 * β = β + 1 by ring,
    Real.Gamma_add_one hβ.ne']
  field_simp [hG, hG₂, hβ.ne']

end LevyProbe
