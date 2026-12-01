module

public import Local.BulkMinorPowerMean

/-! Polynomial mesh sizes absorb into the logarithm-squared failure tail. -/

@[expose] public section

noncomputable section

open Filter
open scoped Real Topology

namespace LevyProbe

/-- The source's fifth-power mesh keeps every prefix below its induction
budget and preserves a logarithm-squared tail on the entire rectangle. -/
theorem eventually_bulk_grid_tail_budget {C : ℝ} (hC : 0 < C) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let M := L*n^5
      let q := C*Real.exp (-(Real.log n)^2/C)
      ((M : ℝ)+1)*q ≤ (n : ℝ)^(-20 : ℝ) ∧
      ((M : ℝ)+1)^2*q ≤ C*Real.exp (-(Real.log n)^2/(2*C)) := by
  let b := (L : ℝ)+1
  have hb : 0 < b := by dsimp [b]; positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (b*C),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (b^2),
    eventually_exp_neg_logSq_div_le_nat_rpow hC 26,
    eventually_exp_neg_logSq_div_le_nat_rpow (show 0 < 2*C by positivity) 11]
    with n hn hB hB₂ hExp hExp₂
  intro M q
  let N := (n : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.mpr (by omega)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hM : (M : ℝ)+1 ≤ b*N^5 := by
    dsimp [M,b,N]
    push_cast
    nlinarith only [one_le_pow₀ hN (n := 5)]
  have hM₀ : 0 ≤ (M : ℝ)+1 := by positivity
  constructor
  · calc
      _ ≤ b*N^5*(C*N^(-26 : ℝ)) :=
        mul_le_mul hM (mul_le_mul_of_nonneg_left hExp hC.le) (by positivity) (by positivity)
      _ = (b*C)*(N^5*N^(-26 : ℝ)) := by ring
      _ ≤ N*(N^5*N^(-26 : ℝ)) := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = _ := by
        rw [show N*(N^5*N^(-26 : ℝ)) = N^(6:ℕ)*N^(-26 : ℝ) by ring,
          ← Real.rpow_natCast N 6, ← Real.rpow_add hN₀]
        norm_num [N]
  · let e := Real.exp (-(Real.log n)^2/(2*C))
    have he : 0 ≤ e := Real.exp_nonneg _
    have hq : q = C*e*e := by
      dsimp [q,e]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hSq : ((M : ℝ)+1)^2*e ≤ 1 := by
      calc
        _ ≤ (b*N^5)^2*N^(-11 : ℝ) :=
          mul_le_mul (pow_le_pow_left₀ hM₀ hM 2) hExp₂ he (by positivity)
        _ = b^2*(N^(10:ℕ)*N^(-11 : ℝ)) := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ N*(N^(10:ℕ)*N^(-11 : ℝ)) := mul_le_mul_of_nonneg_right hB₂ (by positivity)
        _ = 1 := by
          rw [show N*(N^(10:ℕ)*N^(-11 : ℝ)) = N^(11:ℕ)*N^(-11 : ℝ) by ring,
            ← Real.rpow_natCast N 11, ← Real.rpow_add hN₀]
          norm_num
    calc
      _ = (C*e)*(((M : ℝ)+1)^2*e) := by rw [hq]; ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hC.le he) hSq

end LevyProbe
