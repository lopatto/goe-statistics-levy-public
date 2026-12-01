module

public import Gaussian.FactorialCouplingPower

/-! Both the retained-rank and full enlarged exceptional factorial estimates vanish. -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace LevyProbe

/-- The enlarged dimension \(2N-1\) contributes only a fixed factor
to the exceptional power, while the active width is unchanged. -/
theorem lsy_padded_factorial_error_le_power_majorant {n k : ℕ}
    {W e p A K C B P q γ D : ℝ}
    (hW₀ : 0 ≤ W) (he₀ : 0 ≤ e) (hp₀ : 0 ≤ p) (hK : 0 ≤ K) (hB : 0 ≤ B) :
    let N := ((n+1:ℕ):ℝ)
    W ≤ A*N^q → e ≤ C*N^(-γ) → p ≤ P*N^(-D) →
    W^k*(K*e)+(N^k+((2*n+1:ℕ):ℝ)^k)*B*p ≤
      A^k*K*C*N^(q*(k:ℝ)-γ)+(1+(2:ℝ)^k)*B*P*N^((k:ℝ)-D) := by
  intro N hW he hp
  have hN : 0 < N := by unfold N; positivity
  have hM : ((2*n+1:ℕ):ℝ) ≤ 2*N := by
    dsimp only [N]
    push_cast
    linarith only
  have hCount : N^k+((2*n+1:ℕ):ℝ)^k ≤ (1+(2:ℝ)^k)*N^k := by
    calc
      _ ≤ N^k+(2*N)^k := add_le_add le_rfl (pow_le_pow_left₀ (Nat.cast_nonneg _) hM k)
      _ = _ := by rw [mul_pow]; ring
  let B' := ((1+(2:ℝ)^k)/2)*B
  have hB' : 0 ≤ B' := by unfold B'; positivity
  calc
    _ ≤ W^k*(K*e)+((1+(2:ℝ)^k)*N^k)*B*p := by
      gcongr
    _ = W^k*(K*e)+2*N^k*B'*p := by unfold B'; ring
    _ ≤ A^k*K*C*N^(q*(k:ℝ)-γ)+2*B'*P*N^((k:ℝ)-D) :=
      factorialCoupling_error_le_power_majorant hN hW₀ he₀ hK hB' hW he hp
    _ = _ := by unfold B'; ring

/-- The explicit Appendix C error vanishes at any fixed factorial order
with positive slack in the two exponents. -/
theorem tendsto_lsy_padded_factorial_power_majorant {k : ℕ} {q γ D : ℝ}
    (A K C B P : ℝ) (hγ : q*(k:ℝ) < γ) (hD : (k:ℝ) < D) :
    Tendsto (fun n : ℕ =>
      let N := ((n+1:ℕ):ℝ)
      A^k*K*C*N^(q*(k:ℝ)-γ)+(1+(2:ℝ)^k)*B*P*N^((k:ℝ)-D)) atTop (𝓝 0) := by
  let B' := ((1+(2:ℝ)^k)/2)*B
  have h := (tendsto_factorialCoupling_power_majorant A K C B' P hγ hD).comp (tendsto_add_atTop_nat 1)
  have hCoeff : 2*B' = (1+(2:ℝ)^k)*B := by unfold B'; ring
  simp only [Function.comp_def,hCoeff] at h
  exact h

/-- The LSY v4 physical path and center errors become the indicated
microscopic power at a bounded unfolding density. -/
theorem lsy_padded_microscopic_error_le {n : ℕ} {ρ M ε η : ℝ}
    (hρ : 0 ≤ ρ) (hM : ρ ≤ M) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    let N := ((n+1:ℕ):ℝ)
    ε ≤ N^(-100:ℝ) → η ≤ N^(-100:ℝ) →
    N*ρ*(ε+η) ≤ 2*M*N^(-99:ℝ) := by
  intro N hErr hShift
  have hN : 0 < N := by unfold N; positivity
  have hEq : N*N^(-100:ℝ) = N^(-99:ℝ) := by
    calc
      _ = N^(1:ℝ)*N^(-100:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hN]; norm_num
  calc
    _ ≤ N*M*(N^(-100:ℝ)+N^(-100:ℝ)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hM hN.le) (add_le_add hErr hShift)
        (add_nonneg hε hη) (mul_nonneg hN.le (hρ.trans hM))
    _ = 2*M*(N*N^(-100:ℝ)) := by ring
    _ = _ := by rw [hEq]

end LevyProbe
