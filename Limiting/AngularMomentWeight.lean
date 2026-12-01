module

public import Limiting.Sector
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Integrability of the angular Gamma weight, including both endpoints. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Interval

namespace LevyProbe

theorem intervalIntegrable_sin_two_mul_rpow {k : ℝ} (hk : -1 < k) :
    IntervalIntegrable (fun θ : ℝ => Real.sin (2 * θ) ^ k) volume 0 (Real.pi / 2) := by
  by_cases hK : 0 ≤ k
  · have h : Continuous (fun θ : ℝ => Real.sin (2 * θ)) := by fun_prop
    exact (h.rpow_const (fun _ => Or.inr hK)).intervalIntegrable _ _
  have hπ : 0 < Real.pi := Real.pi_pos
  have hC : 0 < 4 / Real.pi := by positivity
  have hM : Measurable (fun θ : ℝ => Real.sin (2 * θ) ^ k) :=
    (measurable_rpow_const k).comp (by fun_prop)
  have h₁ : IntervalIntegrable (fun θ : ℝ => Real.sin (2 * θ) ^ k) volume 0 (Real.pi / 4) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := Real.pi / 4)
      (r := k) hk).const_mul ((4 / Real.pi) ^ k)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 4)] at h ⊢
    refine h.mono' hM.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have hT : 0 < 2 * θ := by linarith [hθ.1]
    have hθ₁ : 2 * θ ≤ Real.pi / 2 := by linarith [hθ.2]
    have hS : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi hT (by linarith)
    have hComp : 4 / Real.pi * θ ≤ Real.sin (2 * θ) :=
      (show 4 / Real.pi * θ = 2 / Real.pi * (2 * θ) by ring).trans_le (Real.mul_le_sin hT.le hθ₁)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hS.le _), ← Real.mul_rpow hC.le hθ.1.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hC hθ.1) hComp (le_of_not_ge hK)
  have h₂ := (h₁.comp_sub_left (Real.pi / 2)).symm
  have hRef (θ : ℝ) : Real.sin (2 * (Real.pi / 2 - θ)) = Real.sin (2 * θ) := by
    rw [show 2 * (Real.pi / 2 - θ) = Real.pi - 2 * θ by ring, Real.sin_pi_sub]
  rw [show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring, sub_zero] at h₂
  simp_rw [hRef] at h₂
  exact h₁.trans h₂

/-- Both endpoint powers in the angular transform are integrable for positive moment order. -/
theorem integrableOn_angularMomentWeight {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun θ : ℝ => Real.sin (2 * θ) ^ (q / 2 - 1)) (Ioo 0 (Real.pi / 2)) :=
  (intervalIntegrable_sin_two_mul_rpow (by linarith : -1 < q / 2 - 1)).1.mono_set Ioo_subset_Ioc_self

end LevyProbe
