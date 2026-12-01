module

public import Limiting.AngularBetaMeasure
public import Limiting.ShiftedPowerIntegral

/-! Uniform beta negative moments when the possible singularity stays away from the endpoints. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Real Interval

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

/-- A shifted power with its center in the middle half of the interval has a uniform
negative moment against the symmetric beta density. -/
theorem integrableOn_betaWeight_mul_shiftedAbs_neg_rpow {β r c : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) (hc : c ∈ Icc (1 / 4) (3 / 4)) :
    IntegrableOn (fun t => angularBetaWeight β β t * |t - c| ^ (-r)) (Ioo (0 : ℝ) 1) ∧
    (∫ t in Ioo (0 : ℝ) 1, angularBetaWeight β β t * |t - c| ^ (-r)) ≤
      ((1 / 8 : ℝ) ^ (β - 1)) ^ 2 * (2 / (1 - r)) +
        (1 / 8 : ℝ) ^ (-r) * ∫ t in Ioo (0 : ℝ) 1, angularBetaWeight β β t := by
  let B := angularBetaWeight β β
  let P (t : ℝ) := |t - c| ^ (-r)
  let M := ((1 / 8 : ℝ) ^ (β - 1)) ^ 2
  let R := (1 / 8 : ℝ) ^ (-r)
  have hBInt : IntegrableOn B (Ioo (0 : ℝ) 1) := integrableOn_angularBetaWeight hβ hβ
  have hPInt : IntegrableOn P (Ioo (0 : ℝ) 1) :=
    (intervalIntegrable_shiftedAbs_neg_rpow hr₁ c 0 1).1.mono_set Ioo_subset_Ioc_self
  have hCInt : IntegrableOn (fun t => M * P t + R * B t) (Ioo (0 : ℝ) 1) :=
    (hPInt.const_mul M).add (hBInt.const_mul R)
  have hMeas : Measurable (fun t => B t * P t) := by
    have hB : Measurable B := measurable_angularBetaWeight β β
    unfold P
    fun_prop
  have hCap (t : ℝ) (ht : t ∈ Ioo 0 1) : B t * P t ≤ M * P t + R * B t := by
    have hB : 0 ≤ B t := angularBetaWeight_nonneg ht
    have hP : 0 ≤ P t := Real.rpow_nonneg (abs_nonneg _) _
    have hM : 0 ≤ M := sq_nonneg _
    have hR : 0 ≤ R := by unfold R; positivity
    by_cases ht' : t ∈ Icc (1 / 8 : ℝ) (7 / 8)
    · have hL : t ^ (β - 1) ≤ (1 / 8 : ℝ) ^ (β - 1) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) ht'.1 (by linarith)
      have hU : (1 - t) ^ (β - 1) ≤ (1 / 8 : ℝ) ^ (β - 1) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [ht'.2]) (by linarith)
      have hBM : B t ≤ M := by
        unfold B M angularBetaWeight
        rw [pow_two]
        exact mul_le_mul hL hU (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) (by positivity)
      exact (mul_le_mul_of_nonneg_right hBM hP).trans (le_add_of_nonneg_right (mul_nonneg hR hB))
    · have hAbs : (1 / 8 : ℝ) ≤ |t - c| := by
        by_cases hLow : t < 1 / 8
        · exact (show (1 / 8 : ℝ) ≤ -(t - c) by linarith [hc.1]).trans (neg_le_abs _)
        · have hHigh : (7 / 8 : ℝ) < t := lt_of_not_ge (fun h => ht' ⟨le_of_not_gt hLow, h⟩)
          exact (show (1 / 8 : ℝ) ≤ t - c by linarith [hc.2]).trans (le_abs_self _)
      have hPR : P t ≤ R := Real.rpow_le_rpow_of_nonpos (by norm_num) hAbs (neg_nonpos.mpr hr.le)
      have h := mul_le_mul_of_nonneg_left hPR hB
      rw [mul_comm (B t) R] at h
      exact h.trans (le_add_of_nonneg_left (mul_nonneg hM hP))
  have hI : IntegrableOn (fun t => B t * P t) (Ioo (0 : ℝ) 1) := by
    refine hCInt.mono' hMeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (angularBetaWeight_nonneg ht : 0 ≤ B t)
      (Real.rpow_nonneg (abs_nonneg _) _))]
    exact hCap t ht
  refine ⟨hI, ?_⟩
  have hBounds := integral_mono_ae hI hCInt ((ae_restrict_mem measurableSet_Ioo).mono hCap)
  rw [integral_add (hPInt.const_mul _) (hBInt.const_mul _), integral_const_mul, integral_const_mul] at hBounds
  have hP : (∫ t in Ioo (0 : ℝ) 1, P t) ≤ 2 / (1 - r) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simpa only [P, sub_zero, Real.one_rpow, mul_one] using
      (integral_shiftedAbs_neg_rpow_le hr hr₁ (a := 0) (b := 1) zero_le_one c)
  have hM : 0 ≤ M := sq_nonneg _
  exact hBounds.trans (add_le_add (mul_le_mul_of_nonneg_left hP hM) le_rfl)

end LevyProbe
