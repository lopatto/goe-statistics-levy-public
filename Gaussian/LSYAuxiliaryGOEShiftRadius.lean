module

public import Gaussian.DysonPaddedDilation
public import Gaussian.LSYPaddedShiftAnchorMargin

/-! The pure auxiliary cutoff fits the actual symmetric bulk chart. -/

@[expose] public section

noncomputable section

open Filter

namespace LevyProbe

/-- The physical support of the cutoff and the initial matching error fit
inside either actual auxiliary chart anchor. -/
theorem eventually_lsy_auxiliaryGOE_rawShift_room
    {δ β ω₁ ε ρ a : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ < 1/2) (hβ : β < 1/2)
    (hTime : ω₁+ε < 1/2) (hρ : 0 < ρ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let G := N^(-δ)
      2*(M^(ω₁-1)*M^ε/ρ)+M^(β-1) ≤ a*(κ*G) := by
  let C := max (1:ℝ) ρ⁻¹
  have hC₁ : 1 ≤ C := le_max_left _ _
  have hC : 0 < C := zero_lt_one.trans_le hC₁
  have hTop : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    omega
  filter_upwards [hTop.eventually (eventually_lsy_shift_cutoff_anchor_margin
    (ωref:=0) (div_pos ha hC) (by simpa using hTime) (by simpa using hβ)),
    hTop.eventually (eventually_shortRangeConstant_le_nat_rpow 4 (show 0 < 1-2*δ by linarith only [hδ₁]))]
    with n hRoom hPow
  intro N M κ G
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hM : 0 < M := Nat.cast_pos.mpr (Nat.succ_pos (2*n))
  have hκ := dysonPaddedEnergyScale_pos n
  have hκG : 0 < κ*G := by positivity
  have hNM : N ≤ M := by unfold N M; push_cast; linarith
  have hG : M^(-δ) ≤ G := Real.rpow_le_rpow_of_nonpos hN hNM (neg_nonpos.mpr hδ)
  have hBase : (1/2:ℝ)*M^(-δ) ≤ κ*G :=
    mul_le_mul (dysonPaddedEnergyScale_bounds n).1 hG (Real.rpow_nonneg hM.le _) hκ.le
  have hRef : M^(0:ℝ)/M ≤ (κ*G)^2 := by
    have hp := mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg hM.le (-1:ℝ))
    change 4*M^(-1:ℝ) ≤ M^(1-2*δ)*M^(-1:ℝ) at hp
    rw [← Real.rpow_add hM,show 1-2*δ+(-1) = -δ+-δ by ring,Real.rpow_add hM] at hp
    rw [Real.rpow_zero,one_div,← Real.rpow_neg_one]
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (1/2:ℝ)*M^(-δ)) hBase 2
    nlinarith only [hp,hh]
  have hFit := hRoom (κ*G) hκG hRef
  have hRadius : 2*(M^(ω₁-1)*M^ε/ρ) ≤ C*(2*(M^(ω₁-1)*M^ε)) := by
    rw [div_eq_mul_inv,show 2*(M^(ω₁-1)*M^ε*ρ⁻¹) = ρ⁻¹*(2*(M^(ω₁-1)*M^ε)) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hError : M^(β-1) ≤ C*M^(β-1) := le_mul_of_one_le_left (by positivity) hC₁
  calc
    _ ≤ C*(2*(M^(ω₁-1)*M^ε)+M^(β-1)) := by rw [mul_add]; exact add_le_add hRadius hError
    _ ≤ C*((a/C)*(κ*G)) := mul_le_mul_of_nonneg_left hFit hC.le
    _ = _ := by field_simp [hC.ne']

end LevyProbe
