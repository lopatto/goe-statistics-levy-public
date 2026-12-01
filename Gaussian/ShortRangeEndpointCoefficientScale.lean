module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial growth of the actual Cauchy and final-row envelope coefficients. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The Nash peak, a near/far threshold of at most the third power
of the auxiliary growth, and the inverse-square tail give a single
eighth-power envelope on the original positive-time clock. -/
theorem shortRange_endpoint_row_coefficient_le
    {G K R peak tail width : ℝ} (hG : 1 ≤ G) (hK : 1 ≤ K)
    (hR : R ≤ G^3) (hPeak : peak ≤ K*G^2)
    (hTail : tail ≤ K) (hWidth : 1 ≤ width) :
    max (peak*(1+(max 1 (2*R))^2)) (4*tail)*Real.pi*(1+1/width) ≤ 10*Real.pi*K*G^8 := by
  have hG₀ := zero_le_one.trans hG
  have hK₀ := zero_le_one.trans hK
  have hPower (m : ℕ) : 1 ≤ G^m := one_le_pow₀ hG
  have hMax : max 1 (2*R) ≤ 2*G^3 := max_le
    (by linarith only [hPower 3]) (mul_le_mul_of_nonneg_left hR (by norm_num))
  have hMaxSq : (max 1 (2*R))^2 ≤ 4*G^6 := by
    refine (pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)) hMax 2).trans_eq ?_
    ring
  have hFive : 1+(max 1 (2*R))^2 ≤ 5*G^6 := by
    linarith only [hMaxSq,hPower 6]
  have hNear : peak*(1+(max 1 (2*R))^2) ≤ 5*K*G^8 := by
    exact (mul_le_mul hPeak hFive (by positivity) (by positivity)).trans_eq (by ring)
  have hFar : 4*tail ≤ 5*K*G^8 := by
    have hKG : K ≤ K*G^8 := le_mul_of_one_le_right hK₀ (hPower 8)
    linarith only [mul_le_mul_of_nonneg_left hTail (by norm_num : (0:ℝ) ≤ 4),hKG,hK₀]
  have hW : 1+1/width ≤ 2 := by
    have h := (div_le_one (zero_lt_one.trans_le hWidth)).mpr hWidth
    linarith only [h]
  have hL := mul_le_mul (mul_le_mul_of_nonneg_right (max_le hNear hFar) Real.pi_pos.le) hW
    (by positivity : 0 ≤ 1+1/width) (by positivity : 0 ≤ (5*K*G^8)*Real.pi)
  exact hL.trans_eq (by ring)

/-- The physical Cauchy envelope coefficient has the same eighth
power uniformly over the original bounded positive density chart. -/
theorem shortRange_physical_cauchy_coefficient_le
    {G K R peak tail ρ : ℝ} (hG : 1 ≤ G) (hK : 1 ≤ K) (hρ : 0 < ρ)
    (hDensityHi : ρ ≤ K) (hDensityLo : ρ⁻¹ ≤ K) (hR₀ : 0 ≤ R) (hR : R ≤ G^3)
    (hPeak : peak ≤ K*G^2) (hTail : tail ≤ K) :
    max (peak*ρ*(1+(max 1 (R/ρ))^2)) (2*tail/ρ) ≤ 2*K^4*G^8 := by
  have hK₀ := zero_le_one.trans hK
  have hG₀ := zero_le_one.trans hG
  have hPower (m : ℕ) : 1 ≤ G^m := one_le_pow₀ hG
  have hRatio : R/ρ ≤ K*G^3 := by
    rw [div_eq_mul_inv,mul_comm R]
    exact mul_le_mul hDensityLo hR hR₀ hK₀
  have hOne : 1 ≤ K*G^3 := (le_mul_of_one_le_right hK₀ (hPower 3)).trans' hK
  have hMax : max 1 (R/ρ) ≤ K*G^3 := max_le hOne hRatio
  have hMaxSq : (max 1 (R/ρ))^2 ≤ K^2*G^6 :=
    (pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)) hMax 2).trans_eq (by ring)
  have hOneSq : 1 ≤ K^2*G^6 := calc
    _ = (1:ℝ)^2 := by norm_num
    _ ≤ (K*G^3)^2 := pow_le_pow_left₀ zero_le_one hOne 2
    _ = _ := by ring
  have hS : 1+(max 1 (R/ρ))^2 ≤ 2*K^2*G^6 := by linarith only [hMaxSq,hOneSq]
  have hNear : peak*ρ*(1+(max 1 (R/ρ))^2) ≤ 2*K^4*G^8 := by
    have hH := mul_le_mul hPeak hDensityHi hρ.le (show 0 ≤ K*G^2 by positivity)
    exact (mul_le_mul hH hS (by positivity) (by positivity)).trans_eq (by ring)
  have hFar : 2*tail/ρ ≤ 2*K^4*G^8 := by
    have hK₂ : K^2 ≤ K^4 := by
      have q := le_mul_of_one_le_right (sq_nonneg K) (one_le_pow₀ hK (n := 2))
      exact q.trans_eq (by ring)
    calc
      _ ≤ 2*K*K := by
        rw [div_eq_mul_inv]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hTail (by norm_num)) hDensityLo (inv_nonneg.mpr hρ.le) (by positivity)
      _ = 2*K^2 := by ring
      _ ≤ 2*K^4 := mul_le_mul_of_nonneg_left hK₂ (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (hPower 8)
  exact max_le hNear hFar

end LevyProbe
