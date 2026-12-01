module

public import Gaussian.ShortRangeDuhamelPowerScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Hierarchy of the initial smearing, auxiliary starts, and long comparison times. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set

namespace LevyProbe

/-- The original no-core-force smoothing times fit the positive
physical cutoff clocks. For every auxiliary choice and long
observation time the profile age is comparable to (t₁), and the
initial spread fits inside the clipped first-moment window. -/
theorem eventually_shortRange_comparison_time_geometry
    {ω₁ ρlo : ℝ} (hω₁ : 0 < ω₁) (hω₁₁ : ω₁ < 1) (hρlo : 0 < ρlo) :
    ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let t₁ := N^(ω₁-1)
      let s₁ := N^(9*ω₁/10-1)
      let s₀ := N^(3*ω₁/5-1)
      1 < N ∧ 0 < s₀ ∧ 1 ≤ N*s₀ ∧ s₀ ≤ s₁ ∧ 2*s₁ ≤ t₁/4 ∧
      2*t₁ ≤ 1 ∧ 1 ≤ N*t₁ ∧
      (∀ s ∈ Icc s₁ (2*s₁), ∀ t ∈ Icc (t₁/2) (2*t₁),
        s ≤ t ∧ t₁/4 ≤ t-s+s₀ ∧ t-s+s₀ ≤ t ∧
          s ≤ Real.pi*ρlo*(t₁/4)) := by
  have hSlack : 0 < ω₁/10 := by positivity
  have hMargin := eventually_shortRangeConstant_le_nat_rpow 8 hSlack
  have hShape := eventually_shortRangeConstant_le_nat_rpow (8/(Real.pi*ρlo)) hSlack
  have hTime := eventually_shortRangeConstant_le_nat_rpow 2 (sub_pos.mpr hω₁₁)
  filter_upwards [eventually_ge_atTop (2:ℕ),hMargin,hShape,hTime] with n hn hM hS hT
  intro N t₁ s₁ s₀
  have hN : 1 < N := by unfold N; exact_mod_cast (show 1<n from hn)
  have hN₀ := zero_lt_one.trans hN
  have hs₀ : 0 < s₀ := Real.rpow_pos_of_pos hN₀ _
  have hs₁ : 0 < s₁ := Real.rpow_pos_of_pos hN₀ _
  have ht₁ : 0 < t₁ := Real.rpow_pos_of_pos hN₀ _
  have hCount (v : ℝ) : N*N^(v-1) = N^v := by
    nth_rw 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hN₀,show (1:ℝ)+(v-1)=v by ring]
  have hS₀ : 1 ≤ N*s₀ := by
    change 1 ≤ N*N^(3*ω₁/5-1)
    rw [hCount]
    exact Real.one_le_rpow hN.le (by positivity)
  have hT₁ : 1 ≤ N*t₁ := by
    change 1 ≤ N*N^(ω₁-1)
    rw [hCount]
    exact Real.one_le_rpow hN.le hω₁.le
  have hOrder : s₀ ≤ s₁ := Real.rpow_le_rpow_of_exponent_le hN.le (by linarith only [hω₁])
  have hRelation : N^(ω₁/10)*s₁ = t₁ := by
    unfold s₁ t₁
    rw [← Real.rpow_add hN₀,show ω₁/10+(9*ω₁/10-1)=ω₁-1 by ring]
  have hEarly : 2*s₁ ≤ t₁/4 := by
    have q := mul_le_mul_of_nonneg_right hM hs₁.le
    change 8*s₁ ≤ N^(ω₁/10)*s₁ at q
    rw [hRelation] at q
    linarith only [q]
  have hWidth : 2*s₁ ≤ Real.pi*ρlo*(t₁/4) := by
    have hQ := (div_le_iff₀ (mul_pos Real.pi_pos hρlo)).mp hS
    have q := mul_le_mul_of_nonneg_right hQ hs₁.le
    change 8*s₁ ≤ (N^(ω₁/10)*(Real.pi*ρlo))*s₁ at q
    rw [mul_right_comm,hRelation] at q
    linarith only [q]
  have hLate : 2*t₁ ≤ 1 := by
    have q := mul_le_mul_of_nonneg_right hT ht₁.le
    change 2*t₁ ≤ N^(1-ω₁)*t₁ at q
    unfold t₁ at q
    rwa [← Real.rpow_add hN₀,show 1-ω₁+(ω₁-1)=0 by ring,Real.rpow_zero] at q
  refine ⟨hN,hs₀,hS₀,hOrder,hEarly,hLate,hT₁,?_⟩
  intro s hs t ht
  exact ⟨by linarith only [hs.2,ht.1,hEarly,ht₁],by linarith only [hs.2,ht.1,hEarly,hs₀],
    by linarith only [hs.1,hOrder],hs.2.trans hWidth⟩

end LevyProbe
