module

public import Gaussian.ShortRangeComparisonEnergyTail
public import Gaussian.ShortRangeComparisonNoiseStartScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform auxiliary-start bound from the two-time comparison estimate. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace LevyProbe

/-- Every auxiliary start after the first choice has the same admissible
endpoint noise threshold. Its failure probability is bounded by the
original two-time estimate for that start. -/
theorem measure_good_shortRangeComparisonEnergyRemainder_fixed_end_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    (diff : ℝ → Ω → ι → ℝ) (drift : ℝ → Ω → ℝ) (good : Set Ω)
    {N s₀ first s b last η noiseConstant : ℝ} (hN : 0 < N) (h₀ : 0 < s₀) (hFirst : 0 < first)
    (hFirstSize : 1 ≤ N * first) (hs : first ≤ s) (hb : b ∈ Icc s last)
    (hC : 0 ≤ noiseConstant) (hη : η ≤ noiseConstant * N⁻¹) {ε : ℝ≥0∞}
    (hTwoTime : P (good ∩ {ω | ∃ u ∈ Icc s last, ∃ v ∈ Icc u last,
      (8 * η) * Real.sqrt (shortRangeBracketBudget s₀ s u) <
        |shortRangeComparisonEnergyRemainder N⁻¹ u diff drift ω v|}) ≤ ε) :
    P (good ∩ {ω | 8 * noiseConstant / (first * Real.sqrt (N * s₀)) <
      |shortRangeComparisonEnergyRemainder N⁻¹ s diff drift ω b|}) ≤ ε := by
  have hs₀ := hFirst.trans_le hs
  have hSize := hFirstSize.trans (mul_le_mul_of_nonneg_left hs hN.le)
  have hLocal := inv_mul_sqrt_shortRangeBracketBudget_start_le hN h₀ hs₀ hSize
  have hUniform : (8 * η) * Real.sqrt (shortRangeBracketBudget s₀ s s) ≤
      8 * noiseConstant / (first * Real.sqrt (N * s₀)) := by
    calc
      _ ≤ (8 * (noiseConstant * N⁻¹)) * Real.sqrt (shortRangeBracketBudget s₀ s s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη (by norm_num)) (Real.sqrt_nonneg _)
      _ = (8 * noiseConstant) * (N⁻¹ * Real.sqrt (shortRangeBracketBudget s₀ s s)) := by ring
      _ ≤ (8 * noiseConstant) * (1 / (s * Real.sqrt (N * s₀))) := mul_le_mul_of_nonneg_left hLocal (by positivity)
      _ ≤ (8 * noiseConstant) * (1 / (first * Real.sqrt (N * s₀))) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)))
        (by positivity)
      _ = _ := by rw [div_eq_mul_inv,one_mul,div_eq_mul_inv]
  refine (measure_mono ?_).trans hTwoTime
  intro ω hω
  exact ⟨hω.1,s,⟨le_rfl,hb.1.trans hb.2⟩,b,hb,hUniform.trans_lt hω.2⟩

end LevyProbe
