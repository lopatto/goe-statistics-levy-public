module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Original polynomial exterior drift and inverse-scale energy errors. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The exterior generator bound from the signed drift only costs
three powers of the particle count, before the polynomial force
bound is added. There is no dependence on microscopic gaps. -/
theorem shortRangeComparison_exterior_generator_le_of_clock
    {N s₀ ρhi clock B gapInv growth K : ℝ}
    (hN : 0 < N) (h₀ : 0 < s₀) (hClock : 0 < clock) (_hρhi : 0 ≤ ρhi)
    (hB₀ : 0 ≤ B) (hGap₀ : 0 ≤ gapInv) (hGrowth : 1 ≤ growth) (hK : 1 ≤ K)
    (hMicro : N⁻¹ ≤ s₀) (hClockK : clock⁻¹ ≤ K)
    (hB : B ≤ K*growth) (hGap : gapInv ≤ K*N) (hDensity : ρhi ≤ K) :
    2*(B/s₀)*gapInv^2+2*ρhi*(B*(s₀⁻¹/(clock*s₀)^2)) ≤
      (2*K^3+2*K^4)*growth*N^3 := by
  have hK₀ := zero_le_one.trans hK
  have hG₀ := zero_le_one.trans hGrowth
  have hS : s₀⁻¹ ≤ N := by
    have q := (inv_le_inv₀ h₀ (inv_pos.mpr hN)).mpr hMicro
    rwa [inv_inv] at q
  have hAge : (clock*s₀)⁻¹ ≤ K*N := by
    rw [mul_inv]
    exact mul_le_mul hClockK hS (inv_nonneg.mpr h₀.le) hK₀
  have hAgeSq : ((clock*s₀)^2)⁻¹ ≤ (K*N)^2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hAge 2
  have hGapSq : gapInv^2 ≤ (K*N)^2 := pow_le_pow_left₀ hGap₀ hGap 2
  have hFirst : 2*(B/s₀)*gapInv^2 ≤ (2*K^3)*growth*N^3 := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul
      (mul_le_mul_of_nonneg_left (mul_le_mul hB hS (inv_nonneg.mpr h₀.le) (by positivity)) (by norm_num))
      hGapSq (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hSecond : 2*ρhi*(B*(s₀⁻¹/(clock*s₀)^2)) ≤ (2*K^4)*growth*N^3 := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hDensity (by norm_num))
      (mul_le_mul hB (mul_le_mul hS hAgeSq (by positivity) hN.le) (by positivity) (by positivity))
      (by positivity) (by positivity)).trans_eq (by ring)
  exact (add_le_add hFirst hSecond).trans_eq (by ring)

/-- A first inverse particle-count power is smaller than the
normalized integrated comparison-energy scale. Thus an arbitrary
power exterior cutoff tail can absorb both exterior error terms. -/
theorem shortRangeComparison_inverse_count_le_energy_clock {N s₀ first : ℝ}
    (hN : 1 ≤ N) (h₀ : 0 < s₀) (hS : s₀ ≤ 1) (hFirst : 0 < first) (hF : first ≤ 1) :
    N⁻¹ ≤ (first*Real.sqrt (N*s₀))⁻¹ := by
  have hN₀ := zero_lt_one.trans_le hN
  have hRoot : Real.sqrt (N*s₀) ≤ N := by
    have q := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hS hN₀.le)
    rw [mul_one] at q
    refine q.trans ?_
    have hSq : N ≤ N^2 := by
      rw [pow_two]
      exact le_mul_of_one_le_left hN₀.le hN
    simpa only [Real.sqrt_sq hN₀.le] using Real.sqrt_le_sqrt hSq
  have hTime : first*Real.sqrt (N*s₀) ≤ N :=
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) hF).trans hRoot
  exact (inv_le_inv₀ hN₀ (mul_pos hFirst (Real.sqrt_pos_of_pos (mul_pos hN₀ h₀)))).mpr hTime

end LevyProbe
