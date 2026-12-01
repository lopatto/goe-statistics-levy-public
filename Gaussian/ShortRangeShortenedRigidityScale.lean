module

public import Gaussian.ShortRangeDuhamelPowerScales
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-! The omitted-force approximation is smaller than the original rigidity tolerance. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter

namespace LevyProbe

/-- At the original separated times, multiplying the omitted force by the whole
window length preserves the power-sized rigidity error. The square-root scale is
controlled by the same original lower bound on the regularity window. -/
theorem eventually_shortRange_shortened_rigidity_budget
    {ξ δ ω₁ ωℓ ωA ω₀ C D : ℝ} (hξδ : ξ < δ)
    (hLong : ω₁+ωA ≤ ω₀) (hCut : ω₁ ≤ ωℓ)
    (hRegularity : ω₁ ≤ (1+ω₀)/4) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ G > 0,
      let N := (n:ℝ)
      N^ω₀/N ≤ G^2 →
      (10*N^ω₁/N)*(C*N^ξ*(N^ωA/N^ω₀+(N^ωℓ)⁻¹+(Real.sqrt (N*G))⁻¹))+
        D*N^ξ/N ≤ N^δ/N := by
  have hBudget := eventually_shortRangeConstant_le_nat_rpow (30*C+D) (sub_pos.mpr hξδ)
  filter_upwards [eventually_ge_atTop (1:ℕ),hBudget] with n hn hBig G hG N hSmooth
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hNG : 0 < N*G := mul_pos hN hG
  have hSmooth' : N^(1+ω₀) ≤ (N*G)^2 := by
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hN).mp hSmooth) hN.le
    rw [Real.rpow_add hN,Real.rpow_one]
    convert h using 1
    ring
  have hRoot (a x : ℝ) (hx : 0 ≤ x) (h : N^a ≤ x^2) : N^(a/2) ≤ x := by
    have h' := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq hx,Real.sqrt_eq_rpow,← Real.rpow_mul hN.le] at h'
    convert h' using 2
    ring
  have hRoot₁ : N^((1+ω₀)/2) ≤ N*G := hRoot _ _ hNG.le hSmooth'
  have hRoot₂ : N^((1+ω₀)/4) ≤ Real.sqrt (N*G) := by
    rw [← Real.sq_sqrt hNG.le] at hRoot₁
    convert hRoot _ _ (Real.sqrt_nonneg (N*G)) hRoot₁ using 2
    ring
  have hA : N^ω₁*(N^ωA/N^ω₀) ≤ 1 := by
    rw [← mul_div_assoc,← Real.rpow_add hN]
    exact (div_le_one₀ (Real.rpow_pos_of_pos hN _)).mpr
      (Real.rpow_le_rpow_of_exponent_le hN₁ hLong)
  have hB : N^ω₁*(N^ωℓ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one₀ (Real.rpow_pos_of_pos hN _)).mpr
      (Real.rpow_le_rpow_of_exponent_le hN₁ hCut)
  have hG₁ : N^ω₁*(Real.sqrt (N*G))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one₀ (Real.sqrt_pos.mpr hNG)).mpr
      ((Real.rpow_le_rpow_of_exponent_le hN₁ hRegularity).trans hRoot₂)
  have hSum : N^ω₁*(N^ωA/N^ω₀+(N^ωℓ)⁻¹+(Real.sqrt (N*G))⁻¹) ≤ 3 := by
    rw [mul_add,mul_add]
    linarith only [hA,hB,hG₁]
  have hControl : (30*C+D)*N^ξ ≤ N^δ := by
    change 30*C+D ≤ N^(δ-ξ) at hBig
    have h := mul_le_mul_of_nonneg_right hBig (Real.rpow_nonneg hN.le ξ)
    rwa [← Real.rpow_add hN,sub_add_cancel] at h
  calc
    _ = (10*C*N^ξ*(N^ω₁*(N^ωA/N^ω₀+(N^ωℓ)⁻¹+(Real.sqrt (N*G))⁻¹))+D*N^ξ)/N := by ring
    _ ≤ (10*C*N^ξ*3+D*N^ξ)/N := by
      exact div_le_div_of_nonneg_right
        (add_le_add_left (mul_le_mul_of_nonneg_left hSum
          (mul_nonneg (mul_nonneg (by norm_num) hC) (Real.rpow_nonneg hN.le ξ))) _) hN.le
    _ = (30*C+D)*N^ξ/N := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hControl hN.le

end LevyProbe
