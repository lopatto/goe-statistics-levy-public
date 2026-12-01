module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Power losses from the active labels and the exceptional event. -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace LevyProbe

/-- `universalityperturbation2`: a polynomial active-label bound degrades the
local error exponent by exactly the number of tested coordinates times the label exponent.
The exceptional probability is charged at the full-size factorial bound. -/
theorem factorialCoupling_error_le_power_majorant {k : ℕ}
    {N W e p A K C B P q γ D : ℝ} (hN : 0 < N) (hW₀ : 0 ≤ W) (he₀ : 0 ≤ e)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hW : W ≤ A*N^q) (he : e ≤ C*N^(-γ))
    (hp : p ≤ P*N^(-D)) :
    W^k*(K*e)+2*N^k*B*p ≤
      A^k*K*C*N^(q*(k : ℝ)-γ)+2*B*P*N^((k : ℝ)-D) := by
  calc
    W^k*(K*e)+2*N^k*B*p ≤ (A*N^q)^k*(K*(C*N^(-γ)))+2*N^k*B*(P*N^(-D)) := by
      apply add_le_add
      · exact mul_le_mul (pow_le_pow_left₀ hW₀ hW k) (mul_le_mul_of_nonneg_left he hK)
          (mul_nonneg hK he₀) (pow_nonneg (hW₀.trans hW) _)
      · exact mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hN.le q k,
        sub_eq_add_neg (q*(k : ℝ)) γ, sub_eq_add_neg (k : ℝ) D,
        Real.rpow_add hN (q*(k : ℝ)) (-γ), Real.rpow_add hN (k : ℝ) (-D),
        Real.rpow_natCast]
      ring

/-- `universalityperturbation2`: the explicit local and exceptional powers both
vanish when the microscopic error and exceptional probability dominate their losses. -/
theorem tendsto_factorialCoupling_power_majorant {k : ℕ} {q γ D : ℝ}
    (A K C B P : ℝ) (hγ : q*(k : ℝ) < γ) (hD : (k : ℝ) < D) :
    Tendsto (fun n : ℕ => A^k*K*C*(n : ℝ)^(q*(k : ℝ)-γ)+2*B*P*(n : ℝ)^((k : ℝ)-D))
      atTop (𝓝 0) := by
  have hγ' : Tendsto (fun n : ℕ => (n : ℝ)^(q*(k : ℝ)-γ)) atTop (𝓝 0) := by
    rw [show q*(k : ℝ)-γ = -(γ-q*(k : ℝ)) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).comp tendsto_natCast_atTop_atTop
  have hD' : Tendsto (fun n : ℕ => (n : ℝ)^((k : ℝ)-D)) atTop (𝓝 0) := by
    rw [show (k : ℝ)-D = -(D-(k : ℝ)) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hD)).comp tendsto_natCast_atTop_atTop
  simpa using (hγ'.const_mul (A^k*K*C)).add (hD'.const_mul (2*B*P))

end LevyProbe
