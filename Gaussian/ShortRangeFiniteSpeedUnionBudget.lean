module

public import Gaussian.ShortRangeFiniteSpeedProbability
public import Gaussian.ShortRangeSelectedFiniteSpeed
import Mathlib.Tactic.FieldSimp

/-! Polynomial bookkeeping for the simultaneous rank and time bounds. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped ENNReal

namespace LevyProbe

/-- The extra inverse power in the original good event and the five powers
reserved in the anchored estimate pay for the rank-pair and left-grid union. -/
theorem shortRange_finiteSpeed_union_powerBudget {n : ℕ} (hn : 2 ≤ n) (D : ℝ) :
    ENNReal.ofReal ((n:ℝ)^(-(D+1)))+(n+1:ℝ≥0∞)*(n:ℝ≥0∞)^2*
      ENNReal.ofReal ((n:ℝ)^(-(D+5))) ≤ ENNReal.ofReal ((n:ℝ)^(-D)) := by
  let N : ℝ := n
  have hN₂ : (2:ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN : 0 < N := by linarith only [hN₂]
  have hPow : (N+1)*N^2 ≤ N^4 := by
    have hUpper : N+1 ≤ N^2 := by
      nlinarith only [hN₂,mul_nonneg (sub_nonneg.mpr hN₂) hN.le]
    exact (mul_le_mul_of_nonneg_right hUpper (sq_nonneg N)).trans_eq (by ring)
  have hAlg : N^4*N^(-(D+5)) = N^(-(D+1)) := by
    rw [← Real.rpow_natCast N 4,← Real.rpow_add hN]
    congr 1
    push_cast
    ring
  have hCmp : (N+1)*N^2*N^(-(D+5)) ≤ N^(-(D+1)) :=
    (mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg hN.le _)).trans_eq hAlg
  have hHalf : N^(-(D+1)) ≤ N^(-D)/2 := by
    rw [show -(D+1) = -D+(-1) by ring,Real.rpow_add hN,Real.rpow_neg_one,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hN.le _) (by norm_num) hN₂
  have hEmbed : ENNReal.ofReal ((N+1)*N^2*N^(-(D+5))) =
      (n+1:ℝ≥0∞)*(n:ℝ≥0∞)^2*ENNReal.ofReal ((n:ℝ)^(-(D+5))) := by
    have h₁ : 0 ≤ (N+1)*N^2 := by positivity
    have h₂ : 0 ≤ N+1 := by positivity
    have hAdd : ENNReal.ofReal (N+1) = ((n:ℝ≥0∞)+1) := by
      rw [ENNReal.ofReal_add hN.le zero_le_one]
      simp [N]
    have hSq : ENNReal.ofReal (N^2) = (n:ℝ≥0∞)^2 := by
      rw [sq,ENNReal.ofReal_mul hN.le]
      simp [N,pow_two]
    rw [ENNReal.ofReal_mul h₁,ENNReal.ofReal_mul h₂,hAdd,hSq]
  rw [← hEmbed,← ENNReal.ofReal_add (Real.rpow_nonneg hN.le _) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [hCmp,hHalf]

/-- The reserve in the anchored entry threshold absorbs the factor n
from the two-time semigroup comparison. -/
theorem shortRange_finiteSpeed_section_threshold {n : ℕ} (hn : 2 ≤ n) {D : ℝ} (hD : 0 < D) :
    (n:ℝ)^(-(D+2)) < (n:ℝ)⁻¹ ∧
      (n:ℝ)*(n:ℝ)^(-(D+2)) ≤ (n:ℝ)^(-D) := by
  have hN₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hN : (1:ℝ) < n := by linarith only [hN₂]
  have hN₀ : (0:ℝ) < n := zero_lt_one.trans hN
  constructor
  · rw [← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt hN (by linarith only [hD])
  · calc
      _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-(D+2)) := by rw [Real.rpow_one]
      _ = (n:ℝ)^(-D-1) := by rw [← Real.rpow_add hN₀]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN.le (by linarith)

/-- The common exponential cutoff budget is enough for the final rank and time union
at every prescribed pair of polynomial probability and entry exponents. -/
theorem eventually_shortRange_finiteSpeed_section_powerBudget {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (C D₁ D₂ : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp C/(Real.exp (c*(n:ℝ)^ε)*((n:ℝ)^(-(D₂+2)))^2)) ≤
        ENNReal.ofReal ((n:ℝ)^(-(D₁+5))) := by
  filter_upwards [eventually_shortRange_cutoff_tail_le hc hε C (D₁+5) (D₂+2)] with n hn
  apply ENNReal.ofReal_le_ofReal
  simpa only [Real.exp_zero,mul_one] using hn C 0 (c*(n:ℝ)^ε) (by rw [add_zero]) le_rfl

end LevyProbe
