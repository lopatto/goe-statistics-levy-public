module

public import Gaussian.ShortRangeComparisonAnalyticBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The comparison bracket constant is uniform over the density chart. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- Enclosing the chart density and normalized source mass in fixed
bounds gives a common bracket constant for all labels and dimensions. -/
theorem shortRangeComparisonKernelBracketConstant_le_of_density_bounds
    {ρ ρlo ρhi mass massMax L W E : ℝ} (hLo : 0 < ρlo) (hρlo : ρlo ≤ ρ) (hρhi : ρ ≤ ρhi)
    (hMass : 0 ≤ mass) (hM : mass ≤ massMax) (hW : 0 ≤ W) :
    shortRangeComparisonKernelBracketConstant ρ ρ mass L W E ≤
      shortRangeComparisonKernelBracketConstant ρlo ρhi massMax L W E := by
  let base := Real.pi*ρ
  let baseLo := Real.pi*ρlo
  have hBase : 0 < base := mul_pos Real.pi_pos (hLo.trans_le hρlo)
  have hBaseLo : 0 < baseLo := mul_pos Real.pi_pos hLo
  have hBaseLe : baseLo ≤ base := mul_le_mul_of_nonneg_left hρlo Real.pi_pos.le
  have hMassMax : 0 ≤ massMax := hMass.trans hM
  have hDiv : mass/(Real.pi*base) ≤ massMax/(Real.pi*baseLo) := by
    refine (div_le_div_of_nonneg_right hM (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left hMassMax (by positivity) (mul_le_mul_of_nonneg_left hBaseLe Real.pi_pos.le)
  have hHeight (k : ℕ) :
      4*(3*Real.exp L*((k.factorial:ℝ)/base^k))*max (2*W) (mass/(Real.pi*base)) ≤
        4*(3*Real.exp L*((k.factorial:ℝ)/baseLo^k))*max (2*W) (massMax/(Real.pi*baseLo)) := by
    have hPow := pow_le_pow_left₀ hBaseLo.le hBaseLe k
    apply mul_le_mul _ (max_le_max le_rfl hDiv) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hBaseLo _) hPow) (by positivity)) (by norm_num)
  have hMassConst : ρ*(18*Real.exp L*(1/base)*mass) ≤ ρhi*(18*Real.exp L*(1/baseLo)*massMax) := by
    apply mul_le_mul hρhi _ (by positivity) ((hLo.trans_le hρlo).le.trans hρhi)
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left zero_le_one hBaseLo hBaseLe) (by positivity)) hM hMass (by positivity)
  change 1+2*W+4*(3*Real.exp L*((0:ℕ).factorial/base^0))*max (2*W) (mass/(Real.pi*base))+
      4*(3*Real.exp L*((1:ℕ).factorial/base^1))*max (2*W) (mass/(Real.pi*base))+
      ρ*(18*Real.exp L*(1/base)*mass)+E ≤
    1+2*W+4*(3*Real.exp L*((0:ℕ).factorial/baseLo^0))*max (2*W) (massMax/(Real.pi*baseLo))+
      4*(3*Real.exp L*((1:ℕ).factorial/baseLo^1))*max (2*W) (massMax/(Real.pi*baseLo))+
      ρhi*(18*Real.exp L*(1/baseLo)*massMax)+E
  linarith only [hHeight 0,hHeight 1,hMassConst]

end LevyProbe
