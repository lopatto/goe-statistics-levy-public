module

public import Gaussian.ShortRangeSmoothingParameters
public import Gaussian.ShortRangeDuhamelPowerScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual no-core-force smoothing powers in LSY v4 (3.197)–(3.199). -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- With zero additional force on the core, (3.199) gives a common
strictly inverse power. The elapsed times use the manuscript's
`N s₁ = (N t₁)^(9/10)` and `N s₀ = (N s₁)^(2/3)`. -/
theorem shortRange_no_force_average_power_bound {N ω₁ ωLarge ell : ℝ}
    (hN : 1 < N) (hω₁ : 0 < ω₁) (hLarge : ω₁ < ωLarge)
    (hEll : N^ωLarge/2 ≤ ell) :
    let t₁ := N^(ω₁-1)
    let s₁ := N^(9*ω₁/10-1)
    let s₀ := N^(3*ω₁/5-1)
    let δ := min (ω₁/5) (4*(ωLarge-ω₁))
    0 < δ ∧ N⁻¹ < s₀ ∧ s₀ < s₁ ∧ s₁ < t₁ ∧
    (s₁/t₁)^2 + (N*t₁/ell)^4 + (t₁/s₁)*((Real.sqrt (N*s₀))⁻¹+s₀/s₁) ≤ 21*N^(-δ) := by
  intro t₁ s₁ s₀ δ
  have hN₀ := zero_lt_one.trans hN
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hBound := shortRange_smoothing_parameter_bounds hN hω₁ hω₁
  have hWhich : min (ω₁/10) (ω₁/3) = ω₁/10 := min_eq_left (by linarith only [hω₁])
  dsimp only at hBound
  rw [hWhich,show ω₁-ω₁/10 = 9*ω₁/10 by ring,
    show 2*(9*ω₁/10)/3 = 3*ω₁/5 by ring] at hBound
  refine ⟨hδ,hBound.1.1,hBound.1.2.1,hBound.1.2.2,?_⟩
  have hMul (v : ℝ) : N*N^(v-1) = N^v := by
    nth_rw 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hN₀,show (1:ℝ)+(v-1)=v by ring]
  have hW : N*t₁ = N^ω₁ := hMul _
  have hExp (v : ℝ) (hv : δ ≤ v) : N^(-v) ≤ N^(-δ) :=
    Real.rpow_le_rpow_of_exponent_le hN.le (neg_le_neg hv)
  have hP₀ : 0 < N^ωLarge := Real.rpow_pos_of_pos hN₀ _
  have hP : 0 < ell := (half_pos hP₀).trans_le hEll
  have hRange : (N*t₁/ell)^4 ≤ 16*N^(-δ) := by
    have hR : N*t₁/ell ≤ 2*N^(ω₁-ωLarge) := by
      rw [hW,Real.rpow_sub hN₀]
      exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hN₀.le _) (half_pos hP₀) hEll).trans_eq
        (by field_simp [hP₀.ne'])
    calc
      _ ≤ (2*N^(ω₁-ωLarge))^4 := pow_le_pow_left₀ (by positivity) hR 4
      _ = 16*N^(-(4*(ωLarge-ω₁))) := by
        rw [mul_pow,← Real.rpow_natCast (N^(ω₁-ωLarge)) 4,← Real.rpow_mul hN₀.le]
        norm_num
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hExp _ (min_le_right _ _)) (by norm_num)
  have hClock : (N*t₁)^(-(1/5):ℝ) ≤ N^(-δ) := by
    rw [hW,← Real.rpow_mul hN₀.le,show ω₁*(-(1/5):ℝ) = -(ω₁/5) by ring]
    exact hExp _ (min_le_left _ _)
  have hForce : N^(-2*ω₁/3) ≤ N^(-δ) := by
    rw [show -2*ω₁/3 = -(2*ω₁/3) by ring]
    exact hExp _ ((min_le_left _ _).trans (by linarith only [hω₁]))
  have hSqrt : (Real.sqrt (N*s₀))⁻¹ = (N*s₀)^(-(1/2):ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_neg (by positivity : 0 ≤ N*s₀)]
  have hAvg : (s₁/t₁)^2 + (N*t₁/ell)^4 + (t₁/s₁)*((Real.sqrt (N*s₀))⁻¹+s₀/s₁) ≤
      (N*t₁/ell)^4 + 3*(N*t₁)^(-(1/5):ℝ) + 2*N^(-2*ω₁/3) := by
    rw [hSqrt]
    refine le_trans ?_ (hBound.2.2.2.2 ell)
    have hTerms : (N*s₀)^(-(1/2):ℝ)+s₀/s₁ ≤
        ((N*s₀)^(-(1/2):ℝ)+N^(-ω₁))+s₀/s₁ :=
      add_le_add (le_add_of_nonneg_right (Real.rpow_nonneg hN₀.le (-ω₁))) le_rfl
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hTerms (by positivity))
  exact hAvg.trans (by linarith only [hRange,hClock,hForce])

/-- The long squared average loses half of the endpoint power after
restricting to the shorter averaging window. Both contributions remain
on the same strictly inverse scale. -/
theorem shortRange_endpoint_coefficient_decay
    {N ω ε δ power firstConstant secondConstant firstScale secondScale : ℝ}
    (hN : 1 < N) (hδ : 2*ε ≤ δ) (hFirst : 0 ≤ firstConstant)
    (hFirstScale : firstScale ≤ firstConstant*N^(ε/4))
    (hSecondScale : secondScale ≤ secondConstant*N^(ε/4))
    (hAverage : power ≤ 21*N^(-δ)) :
    let t₁ := N^(ω-1)
    let t₂ := N^(-ε)*t₁
    (firstScale*Real.sqrt (power/(t₂/t₁)) + secondScale*Real.sqrt (t₂/t₁))/(N*t₁) ≤
      (firstConstant*Real.sqrt 21+secondConstant)*N^(-ε/4)/(N*t₁) := by
  intro t₁ t₂
  have hN₀ := zero_lt_one.trans hN
  have h₁ : 0 < t₁ := Real.rpow_pos_of_pos hN₀ _
  have hRatio : t₂/t₁ = N^(-ε) := by
    unfold t₂
    rw [mul_div_cancel_right₀ _ h₁.ne']
  have hSqrt : Real.sqrt (t₂/t₁) = N^(-ε/2) := by
    rw [hRatio,Real.sqrt_eq_rpow,← Real.rpow_mul hN₀.le]
    congr 1
    ring
  have hA : Real.sqrt (power/(t₂/t₁)) ≤ Real.sqrt 21 * N^(-ε/2) := by
    rw [hRatio]
    refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hAverage (Real.rpow_nonneg hN₀.le _))).trans ?_
    rw [mul_div_assoc,← Real.rpow_sub hN₀,Real.sqrt_mul (by norm_num : 0 ≤ (21:ℝ)),
      Real.sqrt_eq_rpow (N^(-δ - -ε)),← Real.rpow_mul hN₀.le]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hN.le (by linarith only [hδ])
  have hFirst' : firstScale*Real.sqrt (power/(t₂/t₁)) ≤ firstConstant*Real.sqrt 21*N^(-ε/4) := by
    calc
      _ ≤ (firstConstant*N^(ε/4))*(Real.sqrt 21*N^(-ε/2)) := by
        exact mul_le_mul hFirstScale hA (by positivity) (by positivity)
      _ = _ := by rw [mul_mul_mul_comm,← Real.rpow_add hN₀,show ε/4+(-ε/2) = -ε/4 by ring]
  have hSecond' : secondScale*Real.sqrt (t₂/t₁) ≤ secondConstant*N^(-ε/4) := by
    rw [hSqrt]
    refine (mul_le_mul_of_nonneg_right hSecondScale (Real.rpow_nonneg hN₀.le _)).trans_eq ?_
    rw [mul_assoc,← Real.rpow_add hN₀,show ε/4+(-ε/2) = -ε/4 by ring]
  refine (div_le_div_of_nonneg_right (add_le_add hFirst' hSecond') (by positivity)).trans_eq ?_
  rw [← add_mul]

end LevyProbe
