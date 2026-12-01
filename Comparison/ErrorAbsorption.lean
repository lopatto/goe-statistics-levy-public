module

public import Comparison.SiteComparisonRates
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Absorbing the Gaussian and exceptional-event powers after summing sites. -/

@[expose] public section
noncomputable section

namespace LevyProbe

/-- The summed exceptional-event error retains its full probability factor.
A tail exponent beyond the fixed polynomial losses contributes to the
ordinary comparison rate. -/
theorem comparison_absorb_summed_errors {n : ℕ} (hn : 0 < n)
    {ω C₀ P D A B J Q : ℝ} (hω : 0 ≤ ω) (hP : 0 ≤ P)
    (hD : C₀+P+2+ω ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hJ : 0 ≤ J) (hQ : 0 ≤ Q) :
    let N := (n : ℝ)
    A*N^(-ω)*(J+N^(-3:ℝ)+Q*N^C₀) + B*N^2*N^(C₀+P)*(Q+N^(-D)) ≤
      (A+B)*(N^(-ω)*(J+1)+Q*N^(C₀+P+2)) := by
  intro N
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN₀ : 0 < N := zero_lt_one.trans_le hN₁
  have hs : N^(-3:ℝ) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num : (-3:ℝ) ≤ 0)
  have hw : N^(-ω) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hN₁ (neg_nonpos.mpr hω)
  have hQ₀ : 0 ≤ Q*N^C₀ := by positivity
  have hQPow : N^(-ω)*(Q*N^C₀) ≤ Q*N^(C₀+P+2) :=
    (mul_le_of_le_one_left hQ₀ hw).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)) hQ)
  have hCore : N^(-ω)*(J+N^(-3:ℝ)+Q*N^C₀) ≤ N^(-ω)*(J+1)+Q*N^(C₀+P+2) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right hs _) (by positivity)) hQPow
  have hSize : N^2 * N^(C₀+P) = N^(C₀+P+2) := by
    have hsq : N^(2:ℝ) = N^(2:ℕ) := by simpa only [Nat.cast_ofNat] using Real.rpow_natCast N 2
    rw [← hsq, ← Real.rpow_add hN₀]
    exact congrArg (fun x : ℝ => N^x) (by ring)
  have hTail : N^(C₀+P+2)*N^(-D) ≤ N^(-ω) := by
    rw [← Real.rpow_add hN₀]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have hNcore : N^(-ω) ≤ N^(-ω)*(J+1) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have hBad : N^2*N^(C₀+P)*(Q+N^(-D)) ≤ N^(-ω)*(J+1)+Q*N^(C₀+P+2) := by
    rw [hSize, mul_add, mul_comm _ Q, add_comm]
    exact add_le_add (hTail.trans hNcore) le_rfl
  calc
    _ = A*(N^(-ω)*(J+N^(-3:ℝ)+Q*N^C₀)) + B*(N^2*N^(C₀+P)*(Q+N^(-D))) := by ring
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hCore hA) (mul_le_mul_of_nonneg_left hBad hB)

end LevyProbe
