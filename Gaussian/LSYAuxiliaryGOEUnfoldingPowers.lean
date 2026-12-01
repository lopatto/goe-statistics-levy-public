module

public import Gaussian.LSYAuxiliaryGOEAdditiveUnfolding
public import Gaussian.ShortRangeDuhamelPowerScales

/-! Strict microscopic budgets for the native auxiliary additive endpoint. -/

@[expose] public section

noncomputable section

open Filter

namespace LevyProbe

/-- The final unfolding uses the geometric ghost error, the two physical
center errors, and the deterministic row error with strictly positive
power reserves in the original native size. -/
theorem exists_eventually_lsy_auxiliaryGOE_unfoldingError
    {ρ A C γ e ω₀ ω₁ : ℝ} (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hγ : 0 < γ)
    (hGap : e+ω₁ < ω₀/2) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      A*M^(-γ)+M*ρ*(2*N^(-100:ℝ)+2*C*M^(e+ω₁-1-ω₀/2)) ≤ N^(-d) := by
  let d := min γ (min (ω₀/2-e-ω₁) 1)/2
  have hd : 0 < d := half_pos (lt_min hγ (lt_min (by linarith only [hGap]) (by norm_num)))
  have hdγ : 2*d ≤ γ := by dsimp [d]; linarith only [min_le_left γ (min (ω₀/2-e-ω₁) 1)]
  have hdC : 2*d ≤ ω₀/2-e-ω₁ := by
    dsimp [d]; linarith only [(min_le_right γ _).trans (min_le_left (ω₀/2-e-ω₁) (1:ℝ))]
  have hdG : 2*d ≤ (1:ℝ) := by
    dsimp [d]; linarith only [(min_le_right γ _).trans (min_le_right (ω₀/2-e-ω₁) (1:ℝ))]
  have hTop : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    omega
  refine ⟨d,hd,?_⟩
  filter_upwards [hTop.eventually (eventually_shortRangeConstant_le_nat_rpow (A+2*ρ+2*ρ*C) hd)] with n hn
  intro N M
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr (Nat.succ_pos n)
  have hM₁ : 1 ≤ M := Nat.one_le_cast.mpr (Nat.succ_pos (2*n))
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hM : 0 < M := zero_lt_one.trans_le hM₁
  have hNM : N ≤ M := by unfold N M; push_cast; linarith
  have hM₂ : M ≤ N^2 := by unfold N M; push_cast; nlinarith only [sq_nonneg (n:ℝ)]
  have htGhost : N^(-100:ℝ) ≤ M^(-50:ℝ) := by
    have h := Real.rpow_le_rpow_of_nonpos hM hM₂ (by norm_num : (-50:ℝ) ≤ 0)
    rw [← Real.rpow_two,← Real.rpow_mul hN.le,show (2:ℝ)*(-50) = -100 by norm_num] at h
    exact h
  have hMul (v : ℝ) : M*M^v = M^(1+v) := by
    nth_rw 1 [← Real.rpow_one M]
    exact (Real.rpow_add hM 1 v).symm
  have hCenter : M*M^(e+ω₁-1-ω₀/2) ≤ M^(-(2*d)) := by
    rw [hMul]
    exact Real.rpow_le_rpow_of_exponent_le hM₁ (by linarith only [hdC])
  have hGhost : M*N^(-100:ℝ) ≤ M^(-(2*d)) := calc
    _ ≤ M*M^(-50:ℝ) := mul_le_mul_of_nonneg_left htGhost hM.le
    _ = M^(-49:ℝ) := by rw [hMul]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hM₁ (by linarith only [hdG])
  have hRow : M^(-γ) ≤ M^(-(2*d)) := Real.rpow_le_rpow_of_exponent_le hM₁ (by linarith only [hdγ])
  calc
    _ = A*M^(-γ)+(2*ρ)*(M*N^(-100:ℝ))+(2*ρ*C)*(M*M^(e+ω₁-1-ω₀/2)) := by ring
    _ ≤ (A+2*ρ+2*ρ*C)*M^(-(2*d)) := by
      rw [add_mul,add_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hRow hA)
        (mul_le_mul_of_nonneg_left hGhost (by positivity)))
        (mul_le_mul_of_nonneg_left hCenter (by positivity))
    _ ≤ M^(-d) := by
      have hm := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hM.le (-(2*d)))
      change _ ≤ M^d*M^(-(2*d)) at hm
      rwa [← Real.rpow_add hM,show d+(-(2*d)) = -d by ring] at hm
    _ ≤ N^(-d) := Real.rpow_le_rpow_of_nonpos hN hNM (neg_nonpos.mpr hd.le)

end LevyProbe
