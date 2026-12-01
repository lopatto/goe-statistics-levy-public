module

public import Limiting.AngularBetaMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Probability-density bounds for the three radial regions of the beta transition. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Interval

namespace LevyProbe

/-- The small-radius beta mass has the exact power of the cutoff. -/
theorem integral_angularBetaWeight_small_le {β δ : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (∫ R in Ioo (0 : ℝ) (δ / 4), angularBetaWeight (2 * β) (1 - β) R) ≤
      (3 / 4 : ℝ) ^ (-β) * ((δ / 4) ^ (2 * β) / (2 * β)) := by
  let D := angularBetaWeight (2 * β) (1 - β)
  let C := (3 / 4 : ℝ) ^ (-β)
  let a := δ / 4
  have ha : 0 < a := by unfold a; positivity
  have hD : IntegrableOn D (Ioo (0 : ℝ) a) := (integrableOn_angularBetaWeight (by positivity : 0 < 2 * β)
    (sub_pos.mpr hβ₁)).mono_set (fun _ h => ⟨h.1, h.2.trans_le (by unfold a; linarith)⟩)
  have hI : IntegrableOn (fun R : ℝ => R ^ (2 * β - 1)) (Ioo (0 : ℝ) a) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := a) (r := 2 * β - 1) (by linarith)).1.mono_set
      Ioo_subset_Ioc_self
  have hCap (R : ℝ) (hR : R ∈ Ioo (0 : ℝ) a) : D R ≤ C * R ^ (2 * β - 1) := by
    have hRa : R < δ / 4 := hR.2
    have hLower : (3 / 4 : ℝ) ≤ 1 - R := by linarith
    have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 3 / 4) hLower (neg_nonpos.mpr hβ.le)
    unfold D angularBetaWeight C
    rw [show 1 - β - 1 = -β by ring, mul_comm (R ^ (2 * β - 1))]
    exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hR.1.le _)
  have h := setIntegral_mono_on hD (hI.const_mul C) measurableSet_Ioo hCap
  have hJ : (∫ R in Ioo (0 : ℝ) a, R ^ (2 * β - 1)) = a ^ (2 * β) / (2 * β) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le,
      integral_rpow (Or.inl (by linarith)), show 2 * β - 1 + 1 = 2 * β by ring,
      Real.zero_rpow (by positivity : 2 * β ≠ 0), sub_zero]
  rw [integral_const_mul, hJ] at h
  exact h

private theorem rpow_le_four_abs_of_between {q x : ℝ} (h₁ : (1 / 4 : ℝ) ≤ x) (h₂ : x ≤ 4) :
    x ^ q ≤ (4 : ℝ) ^ |q| := by
  by_cases hq : 0 ≤ q
  · rw [abs_of_nonneg hq]
    exact Real.rpow_le_rpow ((by norm_num : 0 ≤ (1 / 4 : ℝ)).trans h₁) h₂ hq
  · have h := Real.rpow_le_rpow_of_nonpos (by norm_num : 0 < (1 / 4 : ℝ)) h₁ (le_of_not_ge hq)
    have hRef : (1 / 4 : ℝ) ^ q = (4 : ℝ) ^ |q| := by
      rw [one_div, Real.inv_rpow (by norm_num : 0 ≤ (4 : ℝ)), ← Real.rpow_neg (by norm_num : 0 ≤ (4 : ℝ)),
        abs_of_neg (lt_of_not_ge hq)]
    exact h.trans_eq hRef

/-- On the comparable-radius interval, the density is uniformly bounded by a power of δ. -/
theorem angularBetaWeight_le_comparable {β δ R : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    (hR₁ : δ / 4 ≤ R) (hR₂ : R ≤ min (4 * δ) (3 / 4)) :
    angularBetaWeight (2 * β) (1 - β) R ≤
      ((1 / 4 : ℝ) ^ (-β) * (4 : ℝ) ^ |2 * β - 1|) * δ ^ (2 * β - 1) := by
  let q := 2 * β - 1
  have hR₀ : 0 ≤ R := (by positivity : 0 ≤ δ / 4).trans hR₁
  have hLower : (1 / 4 : ℝ) ≤ 1 - R := by linarith [hR₂.trans (min_le_right (4 * δ) (3 / 4))]
  have hC := Real.rpow_le_rpow_of_nonpos (by norm_num : 0 < (1 / 4 : ℝ)) hLower (neg_nonpos.mpr hβ.le)
  have hT₁ : (1 / 4 : ℝ) ≤ R / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hT₂ : R / δ ≤ 4 := (div_le_iff₀ hδ).mpr (hR₂.trans (min_le_left _ _))
  have hT : R ^ q ≤ (4 : ℝ) ^ |q| * δ ^ q := by
    have h := mul_le_mul_of_nonneg_right (rpow_le_four_abs_of_between (q := q) hT₁ hT₂)
      (Real.rpow_nonneg hδ.le q)
    rw [Real.div_rpow hR₀ hδ.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hδ q).ne'] at h
    exact h
  unfold angularBetaWeight
  rw [show 1 - β - 1 = -β by ring]
  change R ^ q * (1 - R) ^ (-β) ≤ _
  refine (mul_le_mul hT hC (Real.rpow_nonneg (by linarith) _) (by positivity)).trans_eq ?_
  unfold q
  ring

/-- Multiplying by a negative power lowers only the first beta shape parameter. -/
theorem angularBetaWeight_mul_neg_rpow {a b m R : ℝ} (hR : 0 < R) :
    angularBetaWeight a b R * R ^ (-m) = angularBetaWeight (a - m) b R := by
  unfold angularBetaWeight
  calc
    _ = (R ^ (a - 1) * R ^ (-m)) * (1 - R) ^ (b - 1) := by ring
    _ = _ := by rw [← Real.rpow_add hR, show a - 1 + -m = a - m - 1 by ring]

end LevyProbe
