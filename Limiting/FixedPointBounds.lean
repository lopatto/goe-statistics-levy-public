module

public import Limiting.FixedPoint
public import Limiting.StableInverseBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Upper-half-plane physical fixed points lie in a uniform compact annulus on bounded sets. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

private theorem re_inversePower_lower {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    {D : ℂ} (hD : 0 < D.re) :
    ‖D‖ ^ (-p) * Real.cos (Real.pi * p / 2) ≤ (D ^ ((-p : ℝ) : ℂ)).re := by
  have hangle : |D.arg| * p ≤ Real.pi * p / 2 := by
    have h := (Complex.abs_arg_le_pi_div_two_iff.mpr hD.le)
    nlinarith [mul_le_mul_of_nonneg_right h hp.le]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (abs_nonneg _) hp.le)
    (by nlinarith [Real.pi_pos]) hangle
  rw [Complex.cpow_ofReal_re, mul_neg, Real.cos_neg, ← Real.cos_abs (D.arg * p), abs_mul,
    abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left hcos (Real.rpow_nonneg (norm_nonneg _) _)

private theorem re_phi_lower {α B : ℝ} (hα : 0 < α) (hα₂ : α < 2) (hB : 0 ≤ B) :
    ∃ c > 0, ∀ z w : ℂ, 0 < z.im → ‖z‖ ≤ B → sector (α / 2) w → ‖w‖ ≤ 1 →
      c ≤ (phi α z w).re := by
  let p := α / 2
  let μ := positiveStableMeasure p
  let A := Ioo (0 : ℝ) 1
  let θ := Real.pi * p / 2
  have hp : 0 < p := by dsimp [p]; linarith
  have hp₁ : p < 1 := by dsimp [p]; linarith
  let : IsProbabilityMeasure μ := isProbabilityMeasure_positiveStableMeasure hp hp₁
  have hθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨by dsimp [θ]; nlinarith [Real.pi_pos], by dsimp [θ]; nlinarith [Real.pi_pos]⟩
  have hProb : 0 < μ.real A :=
    ENNReal.toReal_pos (positiveStableMeasure_Ioo_pos hp hp₁ le_rfl zero_lt_one).ne' (measure_ne_top _ _)
  let k := (B + 1) ^ (-p) * Real.cos θ
  have hk : 0 < k := mul_pos (Real.rpow_pos_of_pos (by linarith) _) hθ
  refine ⟨μ.real A * k, mul_pos hProb hk, ?_⟩
  intro z w hz hzB hw hwB
  let f (l : ℝ) := (stableDenominator p z w l ^ ((-p : ℝ) : ℂ)).re
  have hfi : Integrable f μ :=
    (laplaceMoment_eq_integral_stableDenominator hp hp₁ hp hz hw).1.re
  have hDenPos (l : ℝ) (hl : 0 ≤ l) : 0 < (stableDenominator p z w l).re :=
    hz.trans_le (im_le_stableDenominator_re hp hp₁.le hw hl)
  have hNonneg : ∀ᵐ l ∂μ, 0 ≤ f l := by
    filter_upwards [ae_nonneg_positiveStableMeasure hp hp₁] with l hl
    exact (sectorInterior_cpow_neg hp hp₁ (hDenPos l hl)).1.le
  have hlow (l : ℝ) (hl : l ∈ A) : k ≤ f l := by
    have hDen : ‖stableDenominator p z w l‖ ≤ B + 1 := by
      unfold stableDenominator
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, Complex.norm_of_nonneg hl.1.le,
        Complex.norm_cpow_real]
      have hwP : ‖w‖ ^ p⁻¹ ≤ 1 := by
        simpa only [Real.one_rpow] using
          Real.rpow_le_rpow (norm_nonneg w) hwB (inv_nonneg.mpr hp.le)
      linarith [mul_le_mul_of_nonneg_left hwP hl.1.le, hl.2]
    have hn : 0 < ‖stableDenominator p z w l‖ := norm_pos_iff.mpr (by
      intro h
      have h' := hDenPos l hl.1.le
      simp [h] at h')
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hn hDen
      (neg_nonpos.mpr hp.le)) hθ.le).trans (re_inversePower_lower hp hp₁ (hDenPos l hl.1.le))
  have hMon : ∫ _ in A, k ∂μ ≤ ∫ l in A, f l ∂μ :=
    setIntegral_mono_on (integrable_const k) hfi.integrableOn measurableSet_Ioo hlow
  rw [setIntegral_const, smul_eq_mul] at hMon
  have heq : ∫ l, f l ∂μ = (phi α z w).re := by
    rw [phi_eq_integral_stableDenominator hα hα₂ hz hw]
    exact integral_re (laplaceMoment_eq_integral_stableDenominator hp hp₁ hp hz hw).1
  rw [← heq]
  exact hMon.trans (setIntegral_le_integral hfi hNonneg)

/-- `SmallE`: uniform compact bounds for the physical scalar fixed points, including as the
spectral height decreases to zero. -/
theorem fixedPoint_norm_bounds {α B : ℝ} (hα : 0 < α) (hα₂ : α < 2) (hB : 0 ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ B →
      c ≤ ‖fixedPoint α z‖ ∧ ‖fixedPoint α z‖ ≤ C := by
  have hp : 0 < α / 2 := by linarith
  have hp₁ : α / 2 < 1 := by linarith
  obtain ⟨c, hc, hlow⟩ := re_phi_lower hα hα₂ hB
  obtain ⟨C, hC, hhigh⟩ := norm_integral_stableDenominator_inversePower_le hp hp₁
  refine ⟨min 1 c, C + 1, lt_min zero_lt_one hc, by linarith, ?_⟩
  intro z hz hzn
  let w := fixedPoint α z
  have hfix : sector (α / 2) w ∧ phi α z w = w := fixedPoint_spec hα hα₂ hz
  have hwInt : sectorInterior (α / 2) w := hfix.2 ▸ sectorInterior_phi hα hα₂ hz hfix.1
  have hwPos : 0 < ‖w‖ := hwInt.1.trans_le (Complex.re_le_norm w)
  refine ⟨?_, ?_⟩
  · by_cases hwL : ‖w‖ ≤ 1
    · have h := hlow z w hz hzn hfix.1 hwL
      rw [hfix.2] at h
      exact (min_le_right _ _).trans (h.trans (Complex.re_le_norm _))
    · exact (min_le_left _ _).trans (le_of_lt (lt_of_not_ge hwL))
  · have h := hhigh z w (norm_pos_iff.mp hwPos)
    rw [← phi_eq_integral_stableDenominator hα hα₂ hz hfix.1, hfix.2] at h
    by_cases hwL : ‖w‖ ≤ 1
    · linarith
    · exact h.trans ((div_le_self hC.le (le_of_lt (lt_of_not_ge hwL))).trans (by linarith))

end LevyProbe
