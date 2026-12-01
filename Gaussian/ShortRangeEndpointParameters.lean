module

public import Gaussian.ShortRangeSmoothingParameters
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single fixed averaging window covers every homogenization endpoint. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- `universalityperturbation2`: the endpoint neighborhood in LSY
(3.194) uses the rounded width `r = ⌈N^(ω₁ - ε₂/2)⌉`. The same long
averaging window contains the short semigroup interval for every
endpoint `T` with `|T - t₁| ≤ t₂`. -/
theorem shortRange_endpoint_time_and_radius_guards {N ω₁ ε₂ R : ℝ}
    (hN : 1 < N) (hε : 0 < ε₂) (hTime : ε₂ < ω₁) (hLarge : 6 ≤ N^ε₂)
    (hGuard : 2 * R ≤ N^(ε₂/2)) :
    let t₁ := N^(ω₁ - 1)
    let t₂ := N^(-ε₂) * t₁
    let r := ⌈N^(ω₁ - ε₂/2)⌉₊
    0 < t₂ ∧ t₂ ≤ t₁/6 ∧ 1 ≤ N * t₂ ∧ 0 < r ∧
      2 * R * (N * t₂) ≤ (r : ℝ) ∧
      (r : ℝ) ≤ 2 * N * t₁ * N^(-ε₂/2) ∧
      (N * t₂) / (r : ℝ) ≤ N^(-ε₂/2) ∧
      ∀ T ∈ Icc (t₁ - t₂) (t₁ + t₂),
        t₁/2 ≤ T - 2 * t₂ ∧ T - t₂ ≤ 2 * t₁ := by
  intro t₁ t₂ r
  have hN₀ := zero_lt_one.trans hN
  have h₁ : 0 < t₁ := Real.rpow_pos_of_pos hN₀ _
  have h₂ : 0 < t₂ := mul_pos (Real.rpow_pos_of_pos hN₀ _) h₁
  have hT₂ : t₂ ≤ t₁/6 := by
    dsimp only [t₂]
    rw [Real.rpow_neg hN₀.le,div_eq_mul_inv,mul_comm t₁]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (Real.rpow_pos_of_pos hN₀ _) (by norm_num)).mpr hLarge) h₁.le
  have hNTime (v : ℝ) : N * N^(v - 1) = N^v := by
    nth_rw 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hN₀,show (1:ℝ) + (v - 1) = v by ring]
  have hN₂ : N * t₂ = N^(ω₁ - ε₂) := by
    dsimp only [t₂,t₁]
    rw [mul_left_comm, hNTime,← Real.rpow_add hN₀,neg_add_eq_sub]
  let width := N^(ω₁ - ε₂/2)
  have hW₁ : 1 ≤ width := by
    rw [← Real.rpow_zero N]
    exact Real.rpow_le_rpow_of_exponent_le hN.le (by linarith only [hTime,hε])
  have hW : 0 < width := zero_lt_one.trans_le hW₁
  have hr : 0 < r := Nat.ceil_pos.mpr hW
  have hrLo : width ≤ (r : ℝ) := Nat.le_ceil _
  have hrHi : (r : ℝ) ≤ 2 * width := by
    have h := Nat.ceil_lt_add_one hW.le
    change (r : ℝ) < width + 1 at h
    linarith only [h,hW₁]
  have hTimes : 1 ≤ N * t₂ := by
    rw [hN₂,← Real.rpow_zero N]
    exact Real.rpow_le_rpow_of_exponent_le hN.le (sub_nonneg.mpr hTime.le)
  have hGuard' : 2 * R * (N * t₂) ≤ (r : ℝ) := by
    refine (mul_le_mul_of_nonneg_right hGuard (by positivity : 0 ≤ N * t₂)).trans ?_
    rw [hN₂,← Real.rpow_add hN₀,show ε₂/2+(ω₁-ε₂) = ω₁-ε₂/2 by ring]
    exact hrLo
  have hrCap : (r : ℝ) ≤ 2 * N * t₁ * N^(-ε₂/2) := by
    refine hrHi.trans_eq ?_
    unfold width
    rw [mul_assoc 2 N t₁,hNTime ω₁,mul_assoc,← Real.rpow_add hN₀]
    congr 1
    ring
  have hTail : (N * t₂) / (r : ℝ) ≤ N^(-ε₂/2) := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hr)).mpr
    rw [hN₂,show N^(ω₁-ε₂) = N^(-ε₂/2) * width by unfold width; rw [← Real.rpow_add hN₀]; congr 1; ring]
    exact mul_le_mul_of_nonneg_left hrLo (Real.rpow_nonneg hN₀.le _)
  refine ⟨h₂,hT₂,hTimes,hr,hGuard',hrCap,hTail,?_⟩
  intro T hT
  exact ⟨by linarith only [hT.1,hT₂],by linarith only [hT.2,h₁]⟩

end LevyProbe
