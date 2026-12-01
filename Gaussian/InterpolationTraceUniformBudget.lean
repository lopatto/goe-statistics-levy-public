module

public import Gaussian.InterpolationTraceUniformGrid

/-! Polynomial mesh factors are absorbed by the arbitrary-power endpoint events. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- The full Cartesian mesh preserves any prescribed failure exponent. -/
theorem interpolationTraceUniformGrid_probability_budget
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (D : ℝ) :
    let N := (n : ℝ)
    let Q := D+(k : ℝ)+20
    N^(-Q)+N^(-Q)+(((n^16+1 : ℕ) : ℝ)*((n^k+1 : ℕ) : ℝ))*(2*N^(-Q)) ≤ N^(-D) := by
  intro N Q
  have hN₂ : 2 ≤ N := by unfold N; exact_mod_cast hn
  have hN₁ : 1 ≤ N := (by norm_num : (1 : ℝ) ≤ 2).trans hN₂
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have h16 : 1 ≤ N^16 := one_le_pow₀ hN₁
  have hk : 1 ≤ N^k := one_le_pow₀ hN₁
  have hPow : N^16*N^k = N^(16+k) := (pow_add N 16 k).symm
  have hUnit : 1 ≤ N^(16+k) := one_le_pow₀ hN₁
  have hSq : (10 : ℝ) ≤ N^4 :=
    (by norm_num : (10 : ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) hN₂ 4)
  have hCast : (((n^16+1 : ℕ) : ℝ)*((n^k+1 : ℕ) : ℝ)) ≤ 4*N^(16+k) := by
    push_cast
    change (N^16+1)*(N^k+1) ≤ 4*N^(16+k)
    rw [← hPow]
    nlinarith only [mul_le_mul (show N^16+1 ≤ 2*N^16 by linarith only [h16])
      (show N^k+1 ≤ 2*N^k by linarith only [hk]) (show 0 ≤ N^k+1 by positivity)
      (show 0 ≤ 2*N^16 by positivity)]
  have hPowDiv : N^(-Q)*N^(16+k) = N^(-D)/N^4 := by
    rw [show N^(16+k) = N^((16+k:ℕ):ℝ) by rw [Real.rpow_natCast],← Real.rpow_add hN,
      show -Q+((16+k:ℕ):ℝ) = -D-4 by unfold Q; push_cast; ring,
      Real.rpow_sub hN,show N^(4:ℝ)=N^4 by norm_num]
  have hC : N^(-Q)+N^(-Q)+4*N^(16+k)*(2*N^(-Q)) ≤ 10*(N^(-Q)*N^(16+k)) := by
    have h := mul_le_mul_of_nonneg_left hUnit (show 0 ≤ N^(-Q) by positivity)
    nlinarith only [h]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCast (by positivity))).trans (hC.trans ?_)
  rw [hPowDiv,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < N^4)]
  simpa only [mul_comm (N^4)] using mul_le_mul_of_nonneg_right hSq (show 0 ≤ N^(-D) by positivity)

end LevyProbe
