module

public import Gaussian.InterpolationCenterComparison
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The source microscopic height balances the local-law and height-removal errors.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- At height √(t₀/N), the two center rate errors have the same scale. -/
theorem interpolationCenter_cutoff_balance {N t₀ W C ε : ℝ}
    (hN : 1 ≤ N) (ht₀ : 0 < t₀) (hC : 0 ≤ C) (hε : 0 ≤ ε) :
    let η := Real.sqrt (t₀/N)
    (W*N^ε/N)/η+(C/t₀)*η ≤ (W+C)*N^ε/Real.sqrt (N*t₀) := by
  intro η
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hη : 0 < η := Real.sqrt_pos.mpr (div_pos ht₀ hN₀)
  have hSq : η^2 = t₀/N := Real.sq_sqrt (by positivity)
  have hEq : N*η = Real.sqrt (N*t₀) := by
    have hS : (N*η)^2 = N*t₀ := by
      rw [mul_pow,hSq]
      field_simp [hN₀.ne']
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt (by positivity)]
  have hSquare : N*η^2 = t₀ := by rw [hSq]; field_simp [hN₀.ne']
  have hOne : (C/t₀)*η = C/(N*η) := by
    apply (eq_div_iff (mul_pos hN₀ hη).ne').2
    rw [show C/t₀*η*(N*η) = C*(N*η^2)/t₀ by ring,hSquare]
    exact mul_div_cancel_right₀ C ht₀.ne'
  have hGrowth : 1 ≤ N^ε := by
    rw [← Real.rpow_zero N]
    exact Real.rpow_le_rpow_of_exponent_le hN hε
  rw [hOne,← hEq,div_div,← add_div]
  apply div_le_div_of_nonneg_right _ (mul_pos hN₀ hη).le
  have h := mul_le_mul_of_nonneg_left hGrowth hC
  nlinarith only [h]

/-- A fixed-rate time window with `tᵢ=N^(ωᵢ-1)` gives the precise
`N^(ε+ω₁-1-ω₀/2)` center error from Appendix A. -/
theorem interpolationCenter_time_scale {N ω₀ ω₁ ε : ℝ} (hN : 0 < N) :
    N^(ω₁-1)*N^ε/Real.sqrt (N*N^(ω₀-1)) = N^(ε+ω₁-1-ω₀/2) := by
  have he : N*N^(ω₀-1) = N^ω₀ := by
    calc
      _ = N^(1 : ℝ)*N^(ω₀-1) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hN]
        congr 1
        ring
  rw [he,Real.sqrt_eq_rpow,← Real.rpow_mul hN.le,← Real.rpow_add hN,← Real.rpow_sub hN]
  congr 1
  ring

end LevyProbe
