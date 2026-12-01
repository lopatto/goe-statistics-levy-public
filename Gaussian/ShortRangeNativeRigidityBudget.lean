module

public import Gaussian.ShortRangeNativeVarianceClock
public import Gaussian.ShortRangeShortenedRigidityScale

/-! The physical full-time signal comparison uses the original variable clock. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter

namespace LevyProbe

/-- Replacing the actual variance exponent by any lower deterministic
reserve only enlarges the sharp omission bound. Its whole physical time
integral and the original full-path error remain within short-range rigidity. -/
theorem eventually_shortRange_native_rigidityBudget
    {ξ ε ω₁ ωℓ ωA ωref C A : ℝ}
    (hξε : ξ < ε) (hTime : ω₁+ωA ≤ ωref) (hCut : ω₁ ≤ ωℓ)
    (hHeight : ω₁ ≤ (1+ωref)/4) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ (G T ω : ℝ), 0 < G → 0 ≤ T → ωref ≤ ω →
      let N := (n:ℝ)
      N^ωref/N ≤ G^2 → T ≤ 10*N^ω₁/N →
      T*(C*(A*N^ξ)*(N^ωA/N^ω+(N^ωℓ)⁻¹+(Real.sqrt (N*G))⁻¹))+N^ξ/N ≤ N^ε/N := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_shortRange_shortened_rigidity_budget (C:=C*A) (D:=1)
      hξε hTime hCut hHeight (mul_nonneg hC hA)] with n hn hBudget G T ω hG hT hOrder N hBase hUpper
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hPow := Real.rpow_le_rpow_of_exponent_le hN₁ hOrder
  have hRatio : N^ωA/N^ω ≤ N^ωA/N^ωref :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg hN.le _) (Real.rpow_pos_of_pos hN _) hPow
  let err (ζ : ℝ) := C*(A*N^ξ)*(N^ωA/N^ζ+(N^ωℓ)⁻¹+(Real.sqrt (N*G))⁻¹)
  have hBound : err ω ≤ err ωref :=
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add hRatio le_rfl) le_rfl) (by positivity)
  have hNonneg : 0 ≤ err ωref := by dsimp only [err]; positivity
  calc
    _ ≤ (10*N^ω₁/N)*err ωref+N^ξ/N :=
      add_le_add (mul_le_mul hUpper hBound (by dsimp only [err]; positivity)
        (hT.trans hUpper)) le_rfl
    _ = (10*N^ω₁/N)*((C*A)*N^ξ*(N^ωA/N^ωref+(N^ωℓ)⁻¹+(Real.sqrt (N*G))⁻¹))+
      1*N^ξ/N := by dsimp only [err]; ring
    _ ≤ _ := hBudget G hG hBase

end LevyProbe
