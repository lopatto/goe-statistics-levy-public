module

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The fixed-label probability loss is absorbed by the actual polynomial envelope. -/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace LevyProbe

/-- The exact two common-event terms and the averaged section failures
are absorbed at any prescribed inverse power. The exponent covers the
polynomial path envelope and the microscopic averaging slack. -/
theorem shortRange_alphaAverage_power_failure
    {N D envelopePower slackPower envelope slack : ℝ} (hN : 2 ≤ N)
    (hEnvelopePower : 0 ≤ envelopePower) (hSlackPower : 0 ≤ slackPower)
    (hEnvelope : 0 < envelope) (hEnvelope₁ : envelope ≤ N^envelopePower)
    (hSlack : N^(-slackPower) ≤ slack)
    {ε₀ ε : ℝ≥0∞}
    (hε₀ : ε₀ ≤ ENNReal.ofReal (N^(-(D+envelopePower+slackPower+3))))
    (hε : ε ≤ ENNReal.ofReal (N^(-(D+envelopePower+slackPower+3)))) :
    ε₀+(ε₀+(ε+ε₀)/ENNReal.ofReal (slack/envelope)) ≤ ENNReal.ofReal (N^(-D)) := by
  let e := N^(-(D+envelopePower+slackPower+3))
  let f := N^(-(D+3))
  let s := slack/envelope
  have hN₁ : 1 ≤ N := (by norm_num : (1:ℝ) ≤ 2).trans hN
  have hNp : 0 < N := zero_lt_one.trans_le hN₁
  have he : 0 ≤ e := Real.rpow_nonneg hNp.le _
  have hf : 0 ≤ f := Real.rpow_nonneg hNp.le _
  have hS : 0 < s := div_pos ((Real.rpow_pos_of_pos hNp _).trans_le hSlack) hEnvelope
  have hLower : N^(-(envelopePower+slackPower)) ≤ s := calc
    _ = N^(-slackPower)/N^envelopePower := by
      rw [← Real.rpow_sub hNp]
      congr 1
      ring
    _ ≤ N^(-slackPower)/envelope := div_le_div_of_nonneg_left
      (Real.rpow_nonneg hNp.le _) hEnvelope hEnvelope₁
    _ ≤ s := div_le_div_of_nonneg_right hSlack hEnvelope.le
  have hEtoF : e ≤ f := Real.rpow_le_rpow_of_exponent_le hN₁
    (by linarith only [hEnvelopePower,hSlackPower])
  have heS : e/s ≤ f := calc
    _ ≤ e/N^(-(envelopePower+slackPower)) :=
      div_le_div_of_nonneg_left he (Real.rpow_pos_of_pos hNp _) hLower
    _ = f := by
      unfold e f
      rw [← Real.rpow_sub hNp]
      congr 1
      ring
  have hSum : ε+ε₀ ≤ ENNReal.ofReal (e+e) :=
    (add_le_add hε hε₀).trans_eq (ENNReal.ofReal_add he he).symm
  have hRatio : (ε+ε₀)/ENNReal.ofReal s ≤ ENNReal.ofReal (f+f) := calc
    _ ≤ ENNReal.ofReal (e+e)/ENNReal.ofReal s := ENNReal.div_le_div_right hSum _
    _ = ENNReal.ofReal ((e+e)/s) := (ENNReal.ofReal_div_of_pos hS).symm
    _ ≤ ENNReal.ofReal (f+f) := ENNReal.ofReal_le_ofReal (by
      rw [add_div]
      exact add_le_add heS heS)
  have hCommon : ε₀ ≤ ENNReal.ofReal f := hε₀.trans (ENNReal.ofReal_le_ofReal hEtoF)
  have hPower : 4*f ≤ N^(-D) := by
    unfold f
    rw [show -(D+3) = -D-3 by ring,Real.rpow_sub hNp,Real.rpow_ofNat]
    have hN₃ : (4:ℝ) ≤ N^(3:ℕ) :=
      (by norm_num : (4:ℝ) ≤ (2:ℝ)^3).trans (pow_le_pow_left₀ (by norm_num) hN 3)
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (pow_pos hNp _)).mpr
      (mul_le_mul_of_nonneg_right hN₃ (Real.rpow_nonneg hNp.le _) |>.trans_eq (mul_comm _ _))
  calc
    _ ≤ ENNReal.ofReal f+(ENNReal.ofReal f+ENNReal.ofReal (f+f)) :=
      add_le_add hCommon (add_le_add hCommon hRatio)
    _ = ENNReal.ofReal (4*f) := by
      rw [← ENNReal.ofReal_add hf (add_nonneg hf hf),
        ← ENNReal.ofReal_add hf (add_nonneg hf (add_nonneg hf hf))]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal hPower

end LevyProbe
