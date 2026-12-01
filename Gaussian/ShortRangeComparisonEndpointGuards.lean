module

public import Gaussian.ShortRangeDuhamelPowerScales
public import Gaussian.ShortRangeEndpointParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The original late-time radius and kernel threshold fit the energy comparison block. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter

namespace LevyProbe

/-- The original shortened endpoint clock and the integer near-row
radius meet both the inverse-square and the comparison-block guards. -/
theorem eventually_shortRangeComparison_endpoint_guards
    {ω₁ ωLarge ε₂ η : ℝ} (hε₂ : 0 < ε₂) (hClock : ε₂ < ω₁)
    (hLarge : ω₁ < ωLarge) (_hη : 0 ≤ η) (hThreshold : 3*η < ε₂/2) :
    ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let R := (N^η)^3
      let r := ⌈N^(ω₁-ε₂/2)⌉₊
      let ell := ⌊N^ωLarge⌋₊
      6 ≤ N^ε₂ ∧ 2*R ≤ N^(ε₂/2) ∧ r ≤ ell/10 := by
  have hv : 0 < ω₁-ε₂/2 := by linarith only [hε₂,hClock]
  have hl : 0 < ωLarge := by linarith only [hv,hε₂,hLarge]
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_shortRangeConstant_le_nat_rpow 6 hε₂,
    eventually_shortRangeConstant_le_nat_rpow 2 (sub_pos.mpr hThreshold),
    eventually_shortRangeConstant_le_nat_rpow 2 hl,
    eventually_shortRangeConstant_le_nat_rpow 40
      (show 0 < ωLarge-(ω₁-ε₂/2) by linarith only [hLarge,hε₂])] with n hn hClock hR hEll hRoom
  intro N R r ell
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast hn
  have hN := zero_lt_one.trans_le hN₁
  have hA : 1 ≤ N^(ω₁-ε₂/2) := Real.one_le_rpow hN₁ hv.le
  have hUpper : (r:ℝ) ≤ 2*N^(ω₁-ε₂/2) := by
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg hN.le (ω₁-ε₂/2))
    linarith only [h,hA]
  have hLower : (N^ωLarge)/2 ≤ (ell:ℝ) := by
    have h := Nat.lt_floor_add_one (N^ωLarge)
    change 2 ≤ N^ωLarge at hEll
    linarith only [h,hEll]
  have hR₁ : R = N^(3*η) := by
    unfold R
    rw [← Real.rpow_mul_natCast hN.le η 3,show η*((3:ℕ):ℝ)=3*η by norm_num; ring]
  refine ⟨hClock,?_,?_⟩
  · rw [hR₁]
    have q := mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg hN.le (3*η))
    change 2*N^(3*η) ≤ N^(ε₂/2-3*η)*N^(3*η) at q
    rwa [← Real.rpow_add hN,sub_add_cancel] at q
  · have q := mul_le_mul_of_nonneg_right hRoom (Real.rpow_nonneg hN.le (ω₁-ε₂/2))
    change 40*N^(ω₁-ε₂/2) ≤ N^(ωLarge-(ω₁-ε₂/2))*N^(ω₁-ε₂/2) at q
    rw [← Real.rpow_add hN,sub_add_cancel] at q
    have h : 10*(r:ℝ) ≤ (ell:ℝ) := by linarith only [hUpper,hLower,q]
    have hc : 10*r ≤ ell := by exact_mod_cast h
    omega

end LevyProbe
