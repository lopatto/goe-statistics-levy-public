module

public import Gaussian.ShortRangeFiniteSpeedPowerWindows
public import Gaussian.ShortRangeFiniteSpeedUnionBudget
public import Gaussian.ShortRangeFiniteSpeedScales
import Mathlib.Tactic.FieldSimp

/-! Uniform finite-speed budgets at the source powers and logarithmic force scale. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter

namespace LevyProbe

/-- The original logarithmic force bound fits the drift budget, and a
half-sized exponent in the separation scale leaves room for the two-time
semigroup loss in the label-distance condition. -/
theorem eventually_shortRange_finiteSpeed_original_budgets
    {δ ζ b ε k g C forceConstant : ℝ}
    (hδ : 0 ≤ δ) (hδζ : δ < ζ) (hζb : ζ ≤ b) (hε : 0 < ε)
    (hbk : b+ε < k) (hkg : k < g) (hC : 0 < C) (hForce : 0 ≤ forceConstant) (Cψ D₁ D₂ : ℝ) :
    let c := 1/(8*(C+1))
    let J := 2*(4*C+forceConstant)
    ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let r := ⌊N^ζ⌋₊
      let R := ⌊N^b⌋₊
      let distance := ⌊N^(b+ε)⌋₊
      let guard := ⌊N^g⌋₊
      let W := N^(ε/2)
      let E := N^δ/N
      let halfWidth := N^k/N
      let H := forceConstant*(1+Real.log N)
      2 ≤ n ∧ 0 < R ∧ r ≤ R ∧ distance ≤ guard ∧ 1 ≤ W ∧ 0 ≤ H ∧
        4*N*C*E ≤ (r:ℝ) ∧ E ≤ (R:ℝ)/N ∧
        N*C*(c*(R:ℝ)*W^2/N+E) ≤ (distance:ℝ) ∧
        N*C*(halfWidth+(R:ℝ)/N+1/N+E) ≤ (guard:ℝ) ∧
        c*(R:ℝ)*W^2/N ≤ halfWidth ∧ C+2 ≤ 2*W ∧ E ≤ (R:ℝ)*W/N ∧
        (4*C*(1+Real.log N)+H)/W ≤ J ∧
        2*(distance:ℝ) ≤ N^(b+2*ε) ∧
        Real.exp (4*Real.exp 1+4+4*Cψ+2*J+1)/(Real.exp (c*W)*(N^(-(D₂+2)))^2) ≤
          N^(-(D₁+5)) := by
  intro c J
  have hc : 0 < c := by dsimp only [c]; positivity
  have hExp := eventually_shortRange_cutoff_tail_le hc (half_pos hε)
    (4*Real.exp 1+4+4*Cψ+2*J+1) (D₁+5) (D₂+2)
  have hLog := eventually_shortRange_log_budget_le (half_pos hε)
    (C:=4*C+forceConstant) (by positivity)
  filter_upwards [eventually_ge_atTop (2:ℕ),
    eventually_shortRange_finiteSpeed_power_windows hδ hδζ hζb hε hbk hkg hC,
    eventually_shortRangeConstant_le_nat_rpow 2 hε,hLog,hExp] with n hn hPower hTwo hL hE
  let N : ℝ := n
  have hN₂ : (2:ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN₁ : (1:ℝ) ≤ N := (by norm_num : (1:ℝ) ≤ 2).trans hN₂
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  let R := ⌊N^b⌋₊
  let W := N^(ε/2)
  let distance := ⌊N^(b+ε)⌋₊
  have hSep : (R:ℝ)*W^2/(8*(C+1)*N) = c*(R:ℝ)*W^2/N := by
    dsimp only [c]
    rw [← div_div]
    ring
  obtain ⟨hR,hrR,hdg,hW,_,hInner,hError,hTarget,hGuard,hWidth,hWeight,hInitial⟩ := hPower
  change N*C*((R:ℝ)*W^2/(8*(C+1)*N)+N^δ/N) ≤ (distance:ℝ) at hTarget
  change (R:ℝ)*W^2/(8*(C+1)*N) ≤ N^k/N at hWidth
  rw [hSep] at hTarget hWidth
  have hH : 0 ≤ forceConstant*(1+Real.log N) :=
    mul_nonneg hForce (add_nonneg zero_le_one (Real.log_nonneg hN₁))
  have hFar : (4*C*(1+Real.log N)+forceConstant*(1+Real.log N))/W ≤ J := by
    rw [← add_mul]
    exact hL
  have hSepTwo : 2*(distance:ℝ) ≤ N^(b+2*ε) := calc
    _ ≤ 2*N^(b+ε) := mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg hN.le _)) (by norm_num)
    _ ≤ N^ε*N^(b+ε) := mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hN.le _)
    _ = _ := by rw [← Real.rpow_add hN]; congr 1; ring
  refine ⟨hn,hR,hrR,hdg,hW,hH,hInner,hError,hTarget,hGuard,hWidth,hWeight,hInitial,hFar,hSepTwo,?_⟩
  simpa only [Real.exp_zero,mul_one] using
    hE (4*Real.exp 1+4+4*Cψ+2*J+1) 0 (c*W) (by rw [add_zero]) le_rfl

end LevyProbe
