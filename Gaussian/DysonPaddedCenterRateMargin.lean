module

public import Gaussian.DysonPaddedMixedScaleBudgets

/-! The original center derivative margin survives the exact padded normalization.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace LevyProbe

/-- The original smoothing and microscopic rank error leave strict room for
the two positive-height pole neighborhoods in the proof of (3.65). -/
theorem eventually_dysonPadded_centerRate_margin {δ β a r : ℝ}
    (hδ : 0 < δ) (hβ : 0 ≤ β) (hβ₁ : β < 1/2) (ha : 0 < a) (hr : 8*r ≤ a) :
    ∀ᶠ n : ℕ in atTop, ∀ G g t₀ T : ℝ,
      0 < G → G ≤ 1 → ((n+1:ℕ):ℝ)^(δ-1) ≤ g → ((n+1:ℕ):ℝ)^δ*g ≤ t₀ →
      t₀ ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 → T ≤ t₀ →
      let κ := dysonPaddedEnergyScale n
      let M := ((2*n+1:ℕ):ℝ)
      0 < κ*t₀ ∧ κ*t₀ ≤ 1 ∧
        2*(r*(κ*G))+Real.sqrt (κ*T)+κ*t₀+M^(β-1) < a*(κ*G) := by
  filter_upwards [eventually_dysonPadded_mixed_margins hδ hβ hβ₁ (show 0 < a/4 by positivity)
    (show 0 ≤ (0:ℝ) by norm_num)] with n hMargins
  intro G g t₀ T hG hG₁ hg hT₀ hUpper hShort κ M
  obtain ⟨hPos,hOne,hRate,hRoot,hErr,_⟩ := hMargins G g t₀ hG hG₁ hg hT₀ hUpper
  have hK := dysonPaddedEnergyScale_pos n
  have hG' : 0 < κ*G := mul_pos hK hG
  have hWidth := mul_le_mul_of_nonneg_right hr hG'.le
  have hSmall := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hShort hK.le)
  have hPower : (a/4)*(κ*G) = (a*(κ*G))/4 := by ring
  change κ*t₀ ≤ (a/4)*(κ*G) at hRate
  change 3*Real.sqrt (κ*t₀) ≤ (a/4)*(κ*G) at hRoot
  change M^(β-1)+0/M ≤ (a/4)*(κ*G) at hErr
  rw [hPower] at hRate hRoot hErr
  rw [zero_div,add_zero] at hErr
  refine ⟨hPos,hOne,?_⟩
  linarith only [hWidth,hSmall,hRate,hRoot,hErr,mul_pos ha hG']

end LevyProbe
